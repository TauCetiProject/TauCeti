/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.FreeAlgebra
public import TauCeti.RepresentationTheory.EigenQuotient
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.WeightVector
import TauCeti.Algebra.FreeAlgebra
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Hodge–Tate weights that are not jumps of an eigenquotient

Let `ρ i` (`i` in a finite type) be representations of a monoid `Γ` on finite-dimensional
`ℚ_p`-vector spaces `V i`, with a homomorphism `j : Γ → Gal(PadicAlgCl p / ℚ_p)` whose image is a
neighbourhood of `1`, and let `T i s` be endomorphisms of `V i` commuting with each other and with
`Γ`. Let `F i : V i → Q` be an eigenquotient (`TauCeti.IsEigenQuotient`) for eigenvalues
`θ s ∈ PadicAlgCl p`, with representation `r` of `Γ` on the `PadicAlgCl p`-module `Q`, and let
`a : PadicAlgCl p → PadicAlgCl p` be a `ℚ_p`-algebra map, giving the embedding
`γ = a : PadicAlgCl p → ℂ_p`. Suppose that `u` is not a Hodge–Tate weight of `r` at `γ`: `r` has no
nonzero Hodge–Tate map of weight `u` at `γ`.

* A family of Hodge–Tate maps `f i` of weight `u` on the `V i` on which every `T i s` acts by
  the scalar `a (θ s)` vanishes (`TauCeti.IsEigenQuotient.eq_zero_of_mem_hodgeTateMaps`): it
  factors through `r` as a Hodge–Tate map of weight `u` at `γ`.
* If moreover each `V i` is Hodge–Tate, that is, its semilinear maps to `ℂ_p` are spanned by
  Hodge–Tate maps, then some element `c` of the free algebra on the indices `s` takes the value
  `1` at `a ∘ θ` and, through the scalar extensions of the `T i s`, kills every vector of
  Hodge–Tate weight `u` in each `ℂ_p ⊗ V i`
  (`TauCeti.IsEigenQuotient.exists_freeAlgebra_lift_eq_one_and_lift_apply_eq_zero`).

For the second statement, the words in the `T i s` act on the finite-dimensional space of families
of Hodge–Tate maps of weight `u`, with no joint eigenvector of eigenvalues `a ∘ θ` by the first
statement, so `TauCeti.exists_freeAlgebra_lift_eq_one_and_lift_eq_zero` gives `c` killing that
space. A vector `y` of weight `u` is then killed by `c(T)`: a Hodge–Tate map `f` of weight `w`
pairs with `c(T) y` as `f ∘ c(T)`, of weight `w`, pairs with `y`; that vanishes for `w ≠ u` by
Tate's theorem, and because `f ∘ c(T) = 0` for `w = u`. The Hodge–Tate maps span, so `c(T) y = 0`.

Crystalline representations are Hodge–Tate, and the jump of `r` at `γ` in weight `u` is the
dimension of the space of its Hodge–Tate maps of weight `u`, so this applies to crystalline `ρ i`
and a weight `u` that is not a jump of `r` at `γ`.

## Main results

* `TauCeti.IsEigenQuotient.eq_zero_of_mem_hodgeTateMaps`
* `TauCeti.IsEigenQuotient.exists_freeAlgebra_lift_eq_one_and_lift_apply_eq_zero`

## Attribution

Adapts `New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero` and its private
lemmas `eq_zero_of_hodgeTateMaps_eigenvector`, `semilinearPairing_sum_baseChange_eq_zero` and
`sum_baseChange_eq_zero_of_kill_hodgeTateMaps` in `src/Lib/Shimura/Eigenspace.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
representations are crystalline and the combination `c` is a finitely supported family of words;
here they are Hodge–Tate and `c` lies in the free algebra.
-/

public section

open Filter Topology TensorProduct PadicComplex

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {Γ S ι : Type*} [Monoid Γ] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ_[p] (V i)]
  {ρ : ∀ i, Representation ℚ_[p] Γ (V i)} {T : ∀ i, S → Module.End ℚ_[p] (V i)}
  {θ : S → PadicAlgCl p} {Q : Type*} [AddCommGroup Q] [Module (PadicAlgCl p) Q] [Module ℚ_[p] Q]
  [IsScalarTower ℚ_[p] (PadicAlgCl p) Q] {r : Representation (PadicAlgCl p) Γ Q}
  {F : ∀ i, V i →ₗ[ℚ_[p]] Q} {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- Let `F` be an eigenquotient for operators `T i s` commuting with `Γ`, and let
`γ = a : PadicAlgCl p → ℂ_p` for a `ℚ_p`-algebra map `a`. If `r` has no nonzero Hodge–Tate map of
weight `u` at `γ`, then every family of Hodge–Tate maps `f i` of weight `u` on the `V i` on which
each `T i s` acts by the scalar `a (θ s)` vanishes. -/
theorem IsEigenQuotient.eq_zero_of_mem_hodgeTateMaps (h : IsEigenQuotient ρ T θ r F)
    (hT : ∀ i s (g : Γ) (x : V i), T i s (ρ i g x) = ρ i g (T i s x))
    (a : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) {u : ℤ}
    (hr : hodgeTateMaps j r ((algebraMap (PadicAlgCl p) ℂ_[p]).comp a.toRingHom) u = ⊥)
    {f : ∀ i, V i →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]}
    (hf : ∀ i, f i ∈ hodgeTateMaps j (ρ i) (algebraMap ℚ_[p] ℂ_[p]) u)
    (hfT : ∀ i s x, f i (T i s x) = a (θ s) * f i x) : f = 0 := by
  set γ := (algebraMap (PadicAlgCl p) ℂ_[p]).comp a.toRingHom
  -- The `f i` factor through `F` as a `γ`-semilinear map.
  obtain ⟨φ, hφ, -⟩ := h.existsUnique_semilinear_comp_of_commute hT (σ := γ) (M := ℂ_[p])
    (fun i ↦ { toFun := f i
               map_add' := (f i).map_add
               map_smul' := fun c x ↦ by simp [γ, ← IsScalarTower.algebraMap_apply] })
    (fun i s x ↦ hfT i s x)
  simp only [LinearMap.coe_mk, AddHom.coe_mk] at hφ
  -- The factorization is a Hodge–Tate map of weight `u` at `γ`, so it vanishes.
  have hmem : φ ∈ hodgeTateMaps j r γ u := by
    refine mem_hodgeTateMaps_of_span h.span_eq_top
      (fun l ↦ (mem_range_coe_iff_eventually_smul_eq.1 ⟨a l, rfl⟩).comap j) ?_
    simp only [Set.mem_iUnion, Set.mem_range]
    rintro _ ⟨i, x, rfl⟩
    filter_upwards [mem_hodgeTateMaps.mp (hf i) x] with g hg
    rw [← h.map_apply, hφ, hφ, hg]
  rw [hr, Submodule.mem_bot] at hmem
  funext i
  ext x
  rw [← hφ, hmem, LinearMap.zero_apply, Pi.zero_apply, LinearMap.zero_apply]

section Words

variable {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]

private theorem lcompₛₗ_eq_comp (A : Module.End ℚ_[p] W)
    (f : W →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]) :
    LinearMap.lcompₛₗ (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] ℂ_[p]) A f = f ∘ₛₗ A :=
  LinearMap.ext fun _ ↦ by simp

/-- Precomposition with an element `d` of the free algebra, evaluated at endomorphisms `U s` that
commute with the action near `1`, preserves each Hodge–Tate weight. -/
private theorem lift_lcompₛₗ_mem_hodgeTateMaps {π : Representation ℚ_[p] Γ W}
    {U : S → Module.End ℚ_[p] W} (hU : ∀ s x, ∀ᶠ g in comap j (𝓝 1), U s (π g x) = π g (U s x))
    (d : FreeAlgebra (PadicAlgCl p) S) {w : ℤ} {f : W →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]}
    (hf : f ∈ hodgeTateMaps j π (algebraMap ℚ_[p] ℂ_[p]) w) :
    FreeAlgebra.lift (PadicAlgCl p)
        (fun s ↦ LinearMap.lcompₛₗ (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] ℂ_[p]) (U s)) d f ∈
      hodgeTateMaps j π (algebraMap ℚ_[p] ℂ_[p]) w := by
  induction d generalizing f with
  | grade0 r => simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r hf
  | grade1 s => simpa [lcompₛₗ_eq_comp] using (hodgeTateMaps.pull w (U s) (hU s) ⟨f, hf⟩).property
  | mul d d' hd hd' => simpa only [map_mul, mul_apply_eq_comp] using hd (hd' hf)
  | add d d' hd hd' => simpa only [map_add, LinearMap.add_apply] using add_mem (hd hf) (hd' hf)

/-- For pairwise commuting `U s`, the `ℂ_p`-linear extension of `f ∘ d(U)` is the extension of `f`
composed with `d` evaluated at the scalar extensions of the `U s`. -/
private theorem liftBaseChangeSemilinear_lift_lcompₛₗ {U : S → Module.End ℚ_[p] W}
    (hU : ∀ s t, Commute (U s) (U t)) (d : FreeAlgebra (PadicAlgCl p) S)
    (f : W →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]) :
    (FreeAlgebra.lift (PadicAlgCl p)
        (fun s ↦ LinearMap.lcompₛₗ (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] ℂ_[p]) (U s)) d
        f).liftBaseChangeSemilinear (σ := RingHom.id ℂ_[p]) =
      f.liftBaseChangeSemilinear (σ := RingHom.id ℂ_[p]) ∘ₗ
        FreeAlgebra.lift (PadicAlgCl p) (fun s ↦ (U s).baseChange ℂ_[p]) d := by
  have hcomm (s t : S) : Commute ((U s).baseChange ℂ_[p]) ((U t).baseChange ℂ_[p]) :=
    (hU s t).map (Module.End.baseChangeHom ℚ_[p] ℂ_[p] W)
  induction d generalizing f with
  | grade0 r => exact LinearMap.ext_one_tmul fun v ↦ by simp [Algebra.algebraMap_eq_smul_one]
  | grade1 s => exact LinearMap.ext_one_tmul fun v ↦ by simp [lcompₛₗ_eq_comp]
  | mul d d' hd hd' =>
    rw [map_mul, mul_apply_eq_comp, hd, hd', LinearMap.comp_assoc, map_mul,
      ← Module.End.mul_eq_comp, (FreeAlgebra.commute_lift_apply hcomm d' d).eq]
  | add d d' hd hd' =>
    rw [map_add, LinearMap.add_apply, LinearMap.liftBaseChangeSemilinear_add (σ := RingHom.id _),
      hd, hd', map_add, LinearMap.comp_add]

end Words

/-- **Hodge–Tate weights that are not jumps of an eigenquotient.** Let `F` be an eigenquotient for
operators `T i s` commuting with each other and with `Γ`, where the image of `j` is a neighbourhood
of `1` and each `V i` is finite-dimensional and Hodge–Tate (its semilinear maps to `ℂ_p` are
spanned by Hodge–Tate maps `b i l` of weights `k i l`). Let `γ = a : PadicAlgCl p → ℂ_p` for a
`ℚ_p`-algebra map `a`, and let `r` have no nonzero Hodge–Tate map of weight `u` at `γ`. Then some
element `c` of the free algebra on `S` takes the value `1` at `a ∘ θ` and, evaluated at the scalar
extensions of the `T i s`, kills every vector of Hodge–Tate weight `u` in each `ℂ_p ⊗ V i`. -/
theorem IsEigenQuotient.exists_freeAlgebra_lift_eq_one_and_lift_apply_eq_zero [Finite ι]
    [∀ i, Module.Finite ℚ_[p] (V i)] (h : IsEigenQuotient ρ T θ r F) (hj : Set.range j ∈ 𝓝 1)
    (hT : ∀ i s (g : Γ) (x : V i), T i s (ρ i g x) = ρ i g (T i s x))
    (hTT : ∀ i s t, Commute (T i s) (T i t)) {m : ι → Type*} {k : ∀ i, m i → ℤ}
    {b : ∀ i, m i → (V i →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p])}
    (hb : ∀ i l, b i l ∈ hodgeTateMaps j (ρ i) (algebraMap ℚ_[p] ℂ_[p]) (k i l))
    (hb_span : ∀ i, ⊤ ≤ Submodule.span ℂ_[p] (Set.range (b i)))
    (a : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) {u : ℤ}
    (hr : hodgeTateMaps j r ((algebraMap (PadicAlgCl p) ℂ_[p]).comp a.toRingHom) u = ⊥) :
    ∃ c : FreeAlgebra (PadicAlgCl p) S, FreeAlgebra.lift (PadicAlgCl p) (fun s ↦ a (θ s)) c = 1 ∧
      ∀ i, ∀ y ∈ hodgeTateVectors j (ρ i) u,
        FreeAlgebra.lift (PadicAlgCl p) (fun s ↦ (T i s).baseChange ℂ_[p]) c y = 0 := by
  classical
  have (i : ι) : Module.Finite ℂ_[p] (V i →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] ℂ_[p]) :=
    Module.Finite.equiv ((Module.Free.chooseBasis ℚ_[p] (V i)).semilinearMapEquivFun ℂ_[p]
      (algebraMap ℚ_[p] ℂ_[p])).symm
  have (i : ι) : Module.Finite (PadicAlgCl p)
      (hodgeTateMaps j (ρ i) (algebraMap ℚ_[p] ℂ_[p]) u) :=
    finite_hodgeTateMaps hj u
  have hTev (i : ι) (s : S) (x : V i) :
      ∀ᶠ g in comap j (𝓝 1), T i s (ρ i g x) = ρ i g (T i s x) :=
    .of_forall fun g ↦ hT i s g x
  -- The words in the `T i s` act on the families of Hodge–Tate maps of weight `u` by
  -- precomposition, with no joint eigenvector for `a ∘ θ`.
  let Φ (s : S) : Module.End (PadicAlgCl p)
      (∀ i, hodgeTateMaps j (ρ i) (algebraMap ℚ_[p] ℂ_[p]) u) :=
    LinearMap.piMap fun i ↦ hodgeTateMaps.pull u (T i s) (hTev i s)
  obtain ⟨c, hc1, hc0⟩ := exists_freeAlgebra_lift_eq_one_and_lift_eq_zero
    (W := ∀ i, hodgeTateMaps j (ρ i) (algebraMap ℚ_[p] ℂ_[p]) u) (f := Φ)
    (η := fun s ↦ a (θ s)) (fun s t ↦ by
      refine LinearMap.ext fun x ↦ funext fun i ↦ Subtype.ext (LinearMap.ext fun v ↦ ?_)
      simp only [mul_apply_eq_comp, Φ, LinearMap.coe_piMap, Pi.map_apply, hodgeTateMaps.pull_apply,
        LinearMap.comp_apply]
      rw [← mul_apply_eq_comp (T i s), (hTT i s t).eq, mul_apply_eq_comp])
    (fun x hx ↦ by
      have hx0 := h.eq_zero_of_mem_hodgeTateMaps hT a hr (f := fun i ↦ (x i).val)
        (fun i ↦ (x i).property) fun i s v ↦ by
          simpa [Φ, Algebra.smul_def, coe_eq] using
            LinearMap.congr_fun (congrArg Subtype.val (congrFun (hx s) i)) v
      funext i
      exact Subtype.ext (congrFun hx0 i))
  refine ⟨c, hc1, fun i y hy ↦ ?_⟩
  -- On the families of weight `u`, precomposition with the words in the `T i s` acts as `Φ`, so
  -- `c` kills the Hodge–Tate maps of weight `u`.
  have hΦΨ (d : FreeAlgebra (PadicAlgCl p) S) (x : ∀ i, hodgeTateMaps j (ρ i) _ u) :
      (FreeAlgebra.lift (PadicAlgCl p) Φ d x i).val =
        FreeAlgebra.lift (PadicAlgCl p)
          (fun s ↦ LinearMap.lcompₛₗ (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] ℂ_[p]) (T i s)) d
          (x i).val := by
    induction d generalizing x with
    | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 s => simp [Φ, lcompₛₗ_eq_comp, hodgeTateMaps.pull_apply]
    | mul d d' hd hd' => simp only [map_mul, mul_apply_eq_comp, hd, hd']
    | add d d' hd hd' => simp only [map_add, LinearMap.add_apply, Pi.add_apply,
        Submodule.coe_add, hd, hd']
  -- Every Hodge–Tate map `b i l` kills `c(T) y`, and they span.
  refine eq_zero_of_forall_liftBaseChangeSemilinear_apply_eq_zero (hb_span i) fun l ↦ ?_
  rw [← LinearMap.comp_apply, ← liftBaseChangeSemilinear_lift_lcompₛₗ (hTT i)]
  obtain hku | hku := eq_or_ne (k i l) u
  · have hkill := congrArg (fun z ↦ (z i).val) (LinearMap.congr_fun hc0
      (Pi.single i ⟨b i l, hku ▸ hb i l⟩))
    simp only [hΦΨ, Pi.single_eq_same, LinearMap.zero_apply, Pi.zero_apply,
      ZeroMemClass.coe_zero] at hkill
    simp [hkill]
  · exact liftBaseChangeSemilinear_apply_eq_zero_of_mem_hodgeTateVectors hj (Ne.symm hku)
      (lift_lcompₛₗ_mem_hodgeTateMaps (hTev i) c (hb i l)) hy

end TauCeti
