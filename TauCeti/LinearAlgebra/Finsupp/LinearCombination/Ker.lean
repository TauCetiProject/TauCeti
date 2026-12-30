/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.RingTheory.TensorProduct.BaseChange.Kernel

/-!
# Kernels of finite linear combinations

Given a finite family `v : ι → N` of vectors in an `R`-module `N`, let
`V = Fintype.linearCombination R v : (ι → R) →ₗ[R] N`. Saturation for torsion-free `N` follows
from the quotient torsion-freeness instance in `TauCeti.LinearAlgebra.Quotient.Basic`.

Over a domain `R` with fraction field `K`, a family that spans after extension to `K`
has kernel of rank `#ι - finrank R N` by
`Fintype.finrank_ker_linearCombination_of_span_baseChange`. In particular, if the extended
family spans a plane, the kernel has rank `#ι - 2`.

The kernel of `V` is the module of relations between the `v i`. The last section computes relations
along exact sequences `M₁ → M₂ → M₃`: from generators of `M₁` and relations in `M₂` one gets the
relations in `M₃` (`Function.Exact.ker_linearCombination_comp`), from relations in `M₁` and `M₃` one
gets those of an extension (`Function.Exact.span_range_sumElim_eq_ker_sumElim`), and from generators
of `M₂` and relations in `M₃` one gets generators of `M₁`
(`Function.Exact.span_range_eq_top_of_injective`) when `M₁ → M₂` is injective. Relations between
elements of a ring are preserved by flat base change
(`Fintype.span_algebraMap_eq_ker_linearCombination`), and relations between generators of a module
by any base change (`IsBaseChange.span_algebraMap_eq_ker_linearCombination`). Conversely, along a
surjective ring homomorphism `ρ : R → S`, relations over `S` between vectors of an `S`-module lift
to relations over `R`, up to the vectors with coordinates in the kernel of `ρ`
(`Fintype.ker_linearCombination_eq_sup_of_surjective`).

Let the `r j` span the relations between the `v i`, and let the `v i` and the vectors `w k` be
combinations of each other. Then the `w k` are linearly independent exactly when finitely many
identities between the coefficients hold
(`Fintype.linearIndependent_iff_linearCombination_eq_of_span_eq_ker`).
-/

public section

open Module TensorProduct

namespace Fintype

section FractionField

variable {R K N ι : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup N] [Module R N] [Fintype ι]

/-- If the image of `v` spans `K ⊗[R] N` over `K`, then `ker V` has `R`-rank
`#ι - finrank R N`. -/
theorem finrank_ker_linearCombination_of_span_baseChange {v : ι → N}
    (hspan : Submodule.span K (Set.range fun i ↦ (1 : K) ⊗ₜ[R] v i) = ⊤) :
    Module.finrank R (LinearMap.ker (Fintype.linearCombination R v)) =
      Fintype.card ι - Module.finrank R N := by
  let V := Fintype.linearCombination R v
  have htop : (LinearMap.range V).baseChange K = ⊤ := by
    rw [Submodule.baseChange_eq_span, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span
      ⟨v i, Fintype.range_linearCombination R v ▸ Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  let : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  let e := (Submodule.toBaseChange.toLinearEquiv K (LinearMap.range V)).trans
    (LinearEquiv.ofTop _ htop)
  have hfin_range : Module.finrank R (LinearMap.range V) = Module.finrank R N := by
    rw [← (TensorProduct.isBaseChange R (LinearMap.range V) K).finrank_eq, e.finrank_eq,
      (TensorProduct.isBaseChange R N K).finrank_eq]
  have hfn := (Fintype.linearCombination R v).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hfin_range] at hfn
  omega

end FractionField

/-! ### Concrete checks -/

section Checks

-- For an empty sequence of rays (`Fin 0`), the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (v : Fin 0 → N) :
    LinearMap.ker (Fintype.linearCombination R v) = ⊥ := by
  ext x; rw [Submodule.mem_bot, Subsingleton.elim x 0, LinearMap.mem_ker, map_zero]; simp

-- For a single nonzero ray in a torsion-free module, the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) :
    LinearMap.ker (Fintype.linearCombination R ![u]) = ⊥ := by
  ext x
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_one,
    Matrix.cons_val_zero, Submodule.mem_bot, smul_eq_zero, hu, or_false]
  exact ⟨fun h ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ by simp [h]⟩

-- For two copies of a nonzero vector, `ker V` consists of `(x₀, x₁)` with `x₀ + x₁ = 0`.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) (x : Fin 2 → R) :
    x ∈ LinearMap.ker (Fintype.linearCombination R ![u, u]) ↔ x 0 + x 1 = 0 := by
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← add_smul,
    smul_eq_zero, hu, or_false]

-- For `m ≥ 1` copies of a nonzero vector `u`, `ker V` has rank `m - 1`.
example {N : Type*} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {m : ℕ}
    (hm : 1 ≤ m) {u : N} (hu : u ≠ 0) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) =
      m - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle : Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) ≤ 1 := by
    rw [Fintype.range_linearCombination, Set.range_const]
    exact (finrank_span_le_card (R := ℤ) ({u} : Set N)).trans (by simp)
  have hge : 1 ≤ Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) := by
    have hu_mem : u ∈ LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)) :=
      ⟨Pi.single ⟨0, hm⟩ 1, by simp [Fintype.linearCombination_apply]⟩
    have hpos : 0 < Module.finrank ℤ
        (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) :=
      Module.finrank_pos_iff.mpr ⟨⟨u, hu_mem⟩, 0, by simp [hu]⟩
    omega
  have hfn := (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hfn
  omega

end Checks

end Fintype

/-! ### Relations between the members of a finite family

The kernel of `Fintype.linearCombination R v` is the module of relations between the members of the
finite family `v`. The lemmas below compute it, and spanning families, along exact sequences. -/

section Relations

variable {R M₁ M₂ M₃ ι κ μ : Type*} [Ring R] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [Module R M₁] [Module R M₂] [Module R M₃] [Fintype ι] [Fintype κ] [Fintype μ]

/-- If `f` is injective and `f (a j) = φ (r j)`, then the elements of the span of the `r j` killed
by `φ` are the combinations of the `r j` whose coefficients are relations between the `a j`. -/
theorem Fintype.span_range_inf_ker_eq_map {N : Type*} [AddCommGroup N] [Module R N]
    (φ : N →ₗ[R] M₂) (f : M₁ →ₗ[R] M₂) (hf : Function.Injective f) (r : κ → N) (a : κ → M₁)
    (ha : ∀ j, f (a j) = φ (r j)) :
    Submodule.span R (Set.range r) ⊓ LinearMap.ker φ =
      (LinearMap.ker (Fintype.linearCombination R a)).map (Fintype.linearCombination R r) := by
  have hφ : φ ∘ₗ Fintype.linearCombination R r = f ∘ₗ Fintype.linearCombination R a := by
    rw [φ.comp_fintypeLinearCombination, f.comp_fintypeLinearCombination]
    exact congrArg _ (funext ha).symm
  have hker : LinearMap.ker (Fintype.linearCombination R a) =
      (LinearMap.ker φ).comap (Fintype.linearCombination R r) := by
    rw [← LinearMap.ker_comp, hφ, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hf)]
  rw [hker, Submodule.map_comap_eq, Fintype.range_linearCombination]

/-- Let `M₁ → M₂ → M₃` be exact with maps `f` and `g`, and let `a` span `M₁`. The relations between
the `g (v i)` are the first components of the relations in `M₂` between the `v i` and the
`f (a k)`. -/
theorem Function.Exact.ker_linearCombination_comp [DecidableEq ι] {f : M₁ →ₗ[R] M₂}
    {g : M₂ →ₗ[R] M₃} (hfg : Function.Exact f g) (v : ι → M₂) {a : κ → M₁}
    (ha : Submodule.span R (Set.range a) = ⊤) :
    LinearMap.ker (Fintype.linearCombination R (g ∘ v)) =
      (LinearMap.ker (Fintype.linearCombination R (Sum.elim v (f ∘ a)))).map
        (Fintype.linearCombination R (Sum.elim (fun i ↦ Pi.single i (1 : R)) fun _ : κ ↦ 0)) := by
  have hp (d : ι ⊕ κ → R) : Fintype.linearCombination R
      (Sum.elim (fun i ↦ Pi.single i (1 : R)) fun _ : κ ↦ 0) d = d ∘ Sum.inl := by
    ext i
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  ext c
  simp only [LinearMap.mem_ker, ← g.comp_fintypeLinearCombination, LinearMap.comp_apply,
    Submodule.mem_map, hp]
  constructor
  · intro hc
    obtain ⟨z, hz⟩ := (hfg _).mp hc
    obtain ⟨d, rfl⟩ : z ∈ LinearMap.range (Fintype.linearCombination R a) := by
      rw [Fintype.range_linearCombination, ha]
      trivial
    refine ⟨Sum.elim c (-d), ?_, by ext; simp⟩
    simp only [Fintype.linearCombination_apply] at hz ⊢
    simp [← hz]
  · rintro ⟨d, hd, rfl⟩
    refine (hfg _).mpr ⟨-Fintype.linearCombination R a (d ∘ Sum.inr), ?_⟩
    simp only [Fintype.linearCombination_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr] at hd ⊢
    simp [eq_neg_of_add_eq_zero_left hd]

omit [Fintype κ] in
/-- Let `0 → M₁ → M₂ → M₃` be exact with maps `f` and `g`, let `v` span `M₂`, and let the `r j` span
the relations between the `g (v i)`. Then the elements of `M₁` corresponding to the combinations
`∑ i, r j i • v i` span `M₁`. -/
theorem Function.Exact.span_range_eq_top_of_injective {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hf : Function.Injective f) {v : ι → M₂}
    (hv : Submodule.span R (Set.range v) = ⊤) {r : κ → ι → R}
    (hr : Submodule.span R (Set.range r) = LinearMap.ker (Fintype.linearCombination R (g ∘ v)))
    {a : κ → M₁} (ha : ∀ j, f (a j) = Fintype.linearCombination R v (r j)) :
    Submodule.span R (Set.range a) = ⊤ := by
  -- the combinations `∑ i, r j i • v i` span the image of `f`, which is the kernel of `g`
  have hmap : (Submodule.span R (Set.range a)).map f =
      (Submodule.span R (Set.range r)).map (Fintype.linearCombination R v) := by
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    exact congrArg (fun w ↦ Submodule.span R (Set.range w)) (funext ha)
  have hker : LinearMap.ker (Fintype.linearCombination R (g ∘ v)) =
      (LinearMap.range f).comap (Fintype.linearCombination R v) := by
    rw [← g.comp_fintypeLinearCombination, LinearMap.ker_comp, hfg.linearMap_ker_eq]
  have hsurj : Function.Surjective (Fintype.linearCombination R v) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  refine Submodule.map_injective_of_injective hf ?_
  rw [hmap, hr, hker, Submodule.map_comap_eq_of_surjective hsurj, Submodule.map_top]

omit [Fintype κ] [Fintype μ] in
/-- Let `M₁ → M₂ → M₃` be exact with maps `f` and `g`, let `a` span `M₁`, and let the `r j` span the
relations between the `v i`. If `f (a k) = ∑ i, c k i • v i`, then the `r j` and the `c k` together
span the relations between the `g (v i)`. -/
theorem Function.Exact.span_range_sumElim_eq_ker {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) {v : ι → M₂} {r : κ → ι → R}
    (hr : Submodule.span R (Set.range r) = LinearMap.ker (Fintype.linearCombination R v))
    {a : μ → M₁} (ha : Submodule.span R (Set.range a) = ⊤) {c : μ → ι → R}
    (hc : ∀ k, Fintype.linearCombination R v (c k) = f (a k)) :
    Submodule.span R (Set.range (Sum.elim r c)) =
      LinearMap.ker (Fintype.linearCombination R (g ∘ v)) := by
  -- the `c k` are coefficients of generators of the image of `f`, which is the kernel of `g`
  have hmap : (Submodule.span R (Set.range c)).map (Fintype.linearCombination R v) =
      LinearMap.ker g := by
    have h : Fintype.linearCombination R v ∘ c = f ∘ a := funext hc
    rw [hfg.linearMap_ker_eq, ← Submodule.map_top, ← ha, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp, h]
  have hker : LinearMap.ker (Fintype.linearCombination R (g ∘ v)) =
      Submodule.span R (Set.range c) ⊔ LinearMap.ker (Fintype.linearCombination R v) := by
    rw [← g.comp_fintypeLinearCombination, LinearMap.ker_comp, ← hmap, Submodule.comap_map_eq]
  rw [hker, Set.Sum.elim_range, Submodule.span_union, hr, sup_comm]

omit [Fintype κ] [Fintype μ] in
/-- Let `0 → M₁ → M₂ → M₃` be exact with maps `f` and `g`. Let the `q l` span the relations between
elements `u i` of `M₁` and the `r j` those between the `g (v k)`, and suppose that
`∑ k, r j k • v k = f (∑ i, c j i • u i)`. Then the relations between the `v k` and the `f (u i)`
are spanned by the `(r j, -c j)` and the `(0, q l)`. -/
theorem Function.Exact.span_range_sumElim_eq_ker_sumElim {ι' : Type*} [Fintype ι']
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hfg : Function.Exact f g) (hf : Function.Injective f)
    {u : ι' → M₁} {q : μ → ι' → R}
    (hq : Submodule.span R (Set.range q) = LinearMap.ker (Fintype.linearCombination R u))
    {v : ι → M₂} {r : κ → ι → R}
    (hr : Submodule.span R (Set.range r) = LinearMap.ker (Fintype.linearCombination R (g ∘ v)))
    {c : κ → ι' → R}
    (hc : ∀ j, f (Fintype.linearCombination R u (c j)) = Fintype.linearCombination R v (r j)) :
    Submodule.span R (Set.range (Sum.elim (fun j ↦ Sum.elim (r j) (-c j))
      fun l ↦ Sum.elim (0 : ι → R) (q l))) =
        LinearMap.ker (Fintype.linearCombination R (Sum.elim v (f ∘ u))) := by
  -- the general description of the relations of an extension, in pairs `(b, a)` of coefficients
  have hK := TauCeti.ker_coprod_eq_map_prod_top hf hfg.linearMap_comp_eq_zero
    (Fintype.linearCombination R u) ((Finsupp.range_linearCombination R).trans hr)
    (g.comp_fintypeLinearCombination v) (X := Finsupp.linearCombination R c) (by ext j; simp [hc])
  let e : ((ι' → R) × (ι → R)) ≃ₗ[R] (ι ⊕ ι' → R) :=
    (LinearEquiv.prodComm R _ _).trans (LinearEquiv.sumArrowLequivProdArrow ι ι' R R).symm
  have he (x : (ι' → R) × (ι → R)) : e x = Sum.elim x.2 x.1 := by
    obtain ⟨b, a⟩ := x
    ext (i | i) <;> simp [e]
  have hker : LinearMap.ker (Fintype.linearCombination R (Sum.elim v (f ∘ u))) =
      (LinearMap.ker ((f ∘ₗ Fintype.linearCombination R u).coprod
        (Fintype.linearCombination R v))).map e.toLinearMap := by
    have h : Fintype.linearCombination R (Sum.elim v (f ∘ u)) ∘ₗ e.toLinearMap =
        (f ∘ₗ Fintype.linearCombination R u).coprod (Fintype.linearCombination R v) :=
      LinearMap.ext fun x ↦ by simp [he, Fintype.linearCombination_apply, add_comm]
    rw [← h, LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective e.surjective]
  rw [hker, hK, ← hq, LinearMap.prod_eq_sup_map, Submodule.map_sup, Submodule.map_sup, sup_comm,
    Set.Sum.elim_range, Submodule.span_union]
  congr 1
  · rw [← Submodule.map_comp, ← Submodule.map_comp, Submodule.map_top,
      ← Finsupp.range_linearCombination]
    congr 1
    ext j (i | i) <;> simp [he]
  · rw [← Submodule.map_comp, ← Submodule.map_comp, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext l
    ext (i | i) <;> simp [he]

/-- Let the `r j` span the relations between the `v i`. The relations between the combinations
`∑ i, a k i • v i` are the first components of the common relations, over all `i`, between the
coefficients `a k i` and `r j i`. -/
theorem Fintype.ker_linearCombination_linearCombination [DecidableEq μ] {v : ι → M₂}
    {r : κ → ι → R} (hr : Submodule.span R (Set.range r) =
      LinearMap.ker (Fintype.linearCombination R v)) (a : μ → ι → R) :
    LinearMap.ker (Fintype.linearCombination R fun k ↦ Fintype.linearCombination R v (a k)) =
      (⨅ i, LinearMap.ker (Fintype.linearCombination R fun j ↦ Sum.elim a r j i)).map
        (Fintype.linearCombination R (Sum.elim (fun k ↦ Pi.single k (1 : R)) fun _ : κ ↦ 0)) := by
  classical
  have hr' : Function.Exact (Fintype.linearCombination R r) (Fintype.linearCombination R v) :=
    LinearMap.exact_iff.mpr (by rw [Fintype.range_linearCombination, hr])
  refine (hr'.ker_linearCombination_comp a (a := fun j ↦ Pi.single j (1 : R)) ?_).trans ?_
  · exact (congrArg (fun v ↦ Submodule.span R (Set.range v))
      (funext fun j ↦ (Pi.basisFun_apply R κ j).symm)).trans (Pi.basisFun R κ).span_eq
  · congr 1
    ext d
    simp [Fintype.linearCombination_apply, funext_iff, Finset.sum_apply, Function.comp_def]

omit [Fintype κ] in
/-- Let `B` be a flat `A`-algebra and let the `r j` span the relations between the elements `a i` of
`A`. Then their images span the relations between the images of the `a i` in `B`. -/
theorem Fintype.span_algebraMap_eq_ker_linearCombination {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] {a : ι → A} {r : κ → ι → A}
    (hr : Submodule.span A (Set.range r) = LinearMap.ker (Fintype.linearCombination A a)) :
    Submodule.span B (Set.range fun j i ↦ algebraMap A B (r j i)) =
      LinearMap.ker (Fintype.linearCombination B fun i ↦ algebraMap A B (a i)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun b hb ↦ ?_
  · rintro _ ⟨j, rfl⟩
    have h : r j ∈ LinearMap.ker (Fintype.linearCombination A a) :=
      hr ▸ Submodule.subset_span ⟨j, rfl⟩
    simpa [Fintype.linearCombination_apply] using congrArg (algebraMap A B) h
  · obtain ⟨k, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A)
      (f := a) (x := b) (by simpa [Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]
        using hb)
    have hcr (j : Fin k) : (fun i ↦ algebraMap A B (c i j)) ∈
        Submodule.span B (Set.range fun j i ↦ algebraMap A B (r j i)) := by
      have h : (fun i ↦ c i j) ∈ Submodule.span A (Set.range r) := by
        rw [hr]
        simpa [Fintype.linearCombination_apply, mul_comm] using hc j
      have hmap (v : ι → A) :
          (Algebra.linearMap A B).compLeft ι v = fun i ↦ algebraMap A B (v i) := by
        ext i
        simp
      have h' := Submodule.apply_mem_span_image_of_mem_span ((Algebra.linearMap A B).compLeft ι) h
      simp only [← Set.range_comp, Function.comp_def, hmap] at h'
      exact Submodule.span_le_restrictScalars A B _ h'
    have hb' : b = ∑ j, y j • fun i ↦ algebraMap A B (c i j) := by
      ext i
      simp [hy i, Algebra.smul_def, mul_comm]
    exact hb' ▸ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcr j)

omit [Fintype κ] in
/-- **Presentations are preserved by base change.** Let `g : M → N` be a base change along `A → B`.
If the `v i` generate `M` and the `r j` span the relations between them, then the images of the
`r j` span the relations between the `g (v i)`. This needs no flatness of `B`, because
the `v i` generate `M`. For general `v i` it fails: base change along `ℤ → ℤ/2` turns `2 : ℤ`, which
has no relations, into `0`. -/
theorem IsBaseChange.span_algebraMap_eq_ker_linearCombination {A B M N : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module B N] [IsScalarTower A B N] {g : M →ₗ[A] N} (hg : IsBaseChange B g) {v : ι → M}
    (hv : Submodule.span A (Set.range v) = ⊤) {r : κ → ι → A}
    (hr : Submodule.span A (Set.range r) = LinearMap.ker (Fintype.linearCombination A v)) :
    Submodule.span B (Set.range fun j i ↦ algebraMap A B (r j i)) =
      LinearMap.ker (Fintype.linearCombination B fun i ↦ g (v i)) := by
  have hs := (span_range_eq_top_iff_surjective_fintypeLinearCombination A v).mp hv
  -- `Aᴵ → Bᴵ` is a base change, and the map defined by `g ∘ v` extends the one defined by `v`.
  rw [((IsBaseChange.linearMap A B).finitePow ι).ker_eq_span_image_ker_of_surjective hg hs
    (Fintype.linearCombination B fun i ↦ g (v i))
    fun c ↦ by simp [Fintype.linearCombination_apply], ← hr, ← Submodule.map_coe,
    Submodule.map_span, Submodule.span_span_of_tower, ← Set.range_comp]
  exact congrArg (fun w ↦ Submodule.span B (Set.range w)) (funext₂ fun j i ↦ by simp)

omit [Fintype κ] in
/-- Let the `r j` span the relations between the `v i`, and let `v i = ∑ k, b i k • w k` and
`w k = ∑ i, a k i • v i`. The `w k` are linearly independent if and only if `r * b = 0` and
`a * b = 1` as matrices, that is, `∑ i, r j i • b i = 0` for all `j` and `∑ i, a k i • b i` is the
`k`-th standard basis vector for all `k`. -/
theorem Fintype.linearIndependent_iff_linearCombination_eq_of_span_eq_ker [DecidableEq μ]
    {v : ι → M₂} {w : μ → M₂} {r : κ → ι → R} {a : μ → ι → R} {b : ι → μ → R}
    (hr : Submodule.span R (Set.range r) = LinearMap.ker (Fintype.linearCombination R v))
    (hb : ∀ i, v i = Fintype.linearCombination R w (b i))
    (ha : ∀ k, w k = Fintype.linearCombination R v (a k)) :
    LinearIndependent R w ↔ (∀ j, Fintype.linearCombination R b (r j) = 0) ∧
      ∀ k, Fintype.linearCombination R b (a k) = Pi.single k 1 := by
  have hwb (c : ι → R) : Fintype.linearCombination R w (Fintype.linearCombination R b c) =
      Fintype.linearCombination R v c := by
    rw [show v = Fintype.linearCombination R w ∘ b from funext hb,
      ← LinearMap.comp_fintypeLinearCombination, LinearMap.comp_apply]
  have hva (d : μ → R) : Fintype.linearCombination R v (Fintype.linearCombination R a d) =
      Fintype.linearCombination R w d := by
    rw [show w = Fintype.linearCombination R v ∘ a from funext ha,
      ← LinearMap.comp_fintypeLinearCombination, LinearMap.comp_apply]
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  refine ⟨fun h ↦ ⟨fun j ↦ h ?_, fun k ↦ h ?_⟩, fun ⟨hrb, hab⟩ ↦
    (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_⟩
  · rw [hwb, map_zero]
    exact hr.le (Submodule.subset_span ⟨j, rfl⟩)
  · rw [hwb, ← ha, Fintype.linearCombination_apply_single, one_smul]
  · have hle : Submodule.span R (Set.range r) ≤ LinearMap.ker (Fintype.linearCombination R b) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hrb)
    exact (TauCeti.leftInverse_fintypeLinearCombination hab d).symm.trans
      (hle (hr.ge ((hva d).trans hd)))

/-- Let `ρ : R → S` be a surjective ring homomorphism and `σ : M → N` an injective map from an
`R`-module to an `S`-module, semilinear along `ρ`. If the images under `ρ` of the `r j` span the
relations between the `σ (v i)`, then the `r j` and the vectors with coordinates in the kernel of
`ρ` span the relations between the `v i`. -/
theorem Fintype.ker_linearCombination_eq_sup_of_surjective {R S M N ι κ : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] [Fintype ι] {ρ : R →+* S}
    (hρ : Function.Surjective ρ) {σ : M →ₛₗ[ρ] N} (hσ : Function.Injective σ) (v : ι → M)
    (r : κ → ι → R) (hr : Submodule.span S (Set.range fun j i ↦ ρ (r j i)) =
      LinearMap.ker (Fintype.linearCombination S (σ ∘ v))) :
    LinearMap.ker (Fintype.linearCombination R v) =
      Submodule.span R (Set.range r) ⊔ Submodule.pi Set.univ fun _ ↦ RingHom.ker ρ := by
  have : RingHomSurjective ρ := ⟨hρ⟩
  let P := ρ.toSemilinearMap.compLeftSemilinear ι
  have hP : LinearMap.ker P = Submodule.pi Set.univ fun _ ↦ RingHom.ker ρ := by
    ext c
    simp [P, funext_iff]
  have hσP (c : ι → R) : Fintype.linearCombination S (σ ∘ v) (P c) =
      σ (Fintype.linearCombination R v c) := by
    simp [P, Fintype.linearCombination_apply]
  have h : Set.range (fun j i ↦ ρ (r j i)) = P '' Set.range r := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext₂ fun j i ↦ by simp [P])
  rw [← hP, ← Submodule.comap_map_eq, Submodule.map_span, ← h, hr]
  ext c
  simp [hσP, map_eq_zero_iff σ hσ]

end Relations
