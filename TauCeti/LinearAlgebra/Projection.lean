/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Order.SupIndep
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Projections onto the summands of an internal direct sum

Mathlib's `Submodule.projectionOnto` projects a module onto one of two complementary submodules.
A family `Q` of submodules that is `iSupIndep` and spans the whole module presents each `Q i` as
complementary to the supremum of the other summands (`iSupIndep.isCompl_biSup_ne`), so each
summand inherits such a projection.

This file records these projections, `TauCeti.internalProjection`. Their pointwise behaviour and
kernel are Mathlib's lemmas about `Submodule.projectionOnto`, restated for the specialization.
The one fact that goes beyond a single projection is that over a finite index type the projections
sum to the identity, `TauCeti.sum_coe_internalProjection`.

For a single complementary pair `F₀`, `F₁`, the projection onto `F₁` also computes any linear map
vanishing on `F₀` from its values on a basis of `F₁`
(`Submodule.apply_eq_sum_repr_projectionOnto`). When `F₀` is the kernel of a linear form `f` and
`F₁` the line spanned by a vector `v` with `f v = 1`, the projection onto `F₀` is
`w ↦ w - f w • v` (`Submodule.projection_ker_span_singleton_apply`).

A linear map on `M` that takes values in the range of an injective linear map `j` on a direct
summand agrees there with `j ∘ f` for a linear map `f` on `M`: lift it through `j` on the summand
and extend the lift to `M` (`Submodule.exists_forall_apply_eq_of_isComplemented`).

Moving a map `f : α → M` by multiples of a vector `d` which lies on none of its secant lines keeps
it injective (`TauCeti.injective_sub_smul`). This is the algebraic step of projecting along a
direction `d`: every map `x ↦ f x - a x • d`, for instance the projection `f - φ (f) • d` along `d`,
remains injective.

## Main definitions

* `TauCeti.internalProjection`: the projection of `M` onto the summand `Q i` of an internal direct
  sum decomposition, as a linear map `M →ₗ[A] Q i`.
* `LinearMap.IsProj.fixedSubmoduleLcompEquiv`: for a projection `p` onto `N`, the linear maps `f`
  with `f ∘ₗ p = f` are the linear maps on `N`.
* `LinearMap.equivProdKerOfRightInverse`: a linear map `f : V → F` with a linear section splits its
  source as `V ≃ F × ker f`.

## Main results

* `TauCeti.internalProjection_surjective`: the projection onto `Q i` is surjective.
* `TauCeti.ker_internalProjection`: the kernel of the projection onto `Q i` is the supremum of the
  other summands.
* `TauCeti.sum_coe_internalProjection`: over a finite index type the projections onto the summands
  sum to the identity.
* `DirectSum.IsInternal.coe_ofBijective_coeLinearMap_symm_apply_eq_internalProjection`: the
  component supplied by the inverse direct-sum equivalence is the internal projection.
* `Submodule.projection_projection`, `Submodule.projection_projection_eq_zero`: the projections
  onto `p` along `q` and onto `q` along `p` are complementary idempotents.
* `Submodule.projection_apply_eq_of_mem_of_sub_mem`: if `s ∈ p` and `v - s ∈ q`, the projection
  of `v` onto `p` along `q` is `s`.
* `Submodule.projection_mem_of_le`: if `q ≤ q'` and `IsCompl p q`, projecting onto `p` along `q`
  maps `q'` into itself.
* `Submodule.projection_map_apply_of_mem`: an additive homomorphism preserving the two
  summands commutes with the projections.
* `Submodule.apply_eq_sum_repr_projectionOnto`: a linear map vanishing on `F₀` is determined by
  its values on a basis of a complement of `F₀`.
* `LinearMap.isCompl_span_singleton_ker`: if `f v = 1`, then `R ∙ v` and `ker f` are
  complementary.
* `Submodule.projection_ker_span_singleton_apply`: the projection onto the kernel of a linear
  form `f` along a vector `v` with `f v = 1` is `w ↦ w - f w • v`.
* `Submodule.exists_projection_eq_smul`: projecting onto a line `R ∙ r` along the kernel of a
  linear form `f` gives `c • r` with `f w = c * f r`.
* `Submodule.comap_subtype_le_map_projectionOnto`: the part of a submodule `N` lying in `F₀` lies
  in the projection of `N` onto `F₀`.
* `Submodule.exists_forall_apply_eq_of_isComplemented`: a linear map that takes values in the range
  of an injection `j` on a direct summand agrees there with `j ∘ f` for some linear map `f`.
* `LinearMap.apply_linearProjOfIsCompl`: composed with the injection `i`, the projection
  `LinearMap.linearProjOfIsCompl` onto the domain of `i` is the projection onto the range of `i`.
* `TauCeti.injective_sub_smul`: `x ↦ f x - a x • d` is injective when no secant of `f` is a
  multiple of `d`.
* `Submodule.exists_retraction_preserving` gives a retraction onto one submodule
  that preserves a second submodule when all submodules have complements.

## Implementation notes

The decomposition is spelled as `iSupIndep Q` together with `⨆ i, Q i = ⊤` rather than as
`DirectSum.IsInternal`, which carries a `DecidableEq` hypothesis on the index type that nothing
here needs; `DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top` converts between the two.
-/

public section

section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If a linear functional `f` takes the value one at `v`, then the line `R ∙ v` and the kernel
of `f` are complementary submodules: every vector `x` is `f x • v` plus a vector of the kernel. -/
theorem LinearMap.isCompl_span_singleton_ker {f : M →ₗ[R] R} {v : M} (hf : f v = 1) :
    IsCompl (R ∙ v) (LinearMap.ker f) := by
  rw [← LinearMap.range_toSpanSingleton]
  apply LinearMap.isCompl_range_ker_of_leftInverse
  intro r
  simp [hf]

end

namespace TauCeti

universe u v w

variable {A : Type u} {M : Type v} [Ring A] [AddCommGroup M] [Module A M]
variable {ι : Type w} {Q : ι → Submodule A M}

/-- The projection of `M` onto the summand `Q i` of an internal direct sum decomposition, along the
supremum of the other summands. -/
noncomputable def internalProjection (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤) (i : ι) :
    M →ₗ[A] Q i :=
  (Q i).projectionOnto _ (hQi.isCompl_biSup_ne hQt i)

/-- The projection onto `Q i` fixes the elements of `Q i`. -/
theorem internalProjection_apply_of_mem (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤) {i : ι} {x : M}
    (hx : x ∈ Q i) : internalProjection hQi hQt i x = ⟨x, hx⟩ :=
  Submodule.projectionOnto_apply_of_mem_left _ hx

/-- The projection onto `Q i` restricts to the identity on `Q i`. -/
@[simp]
theorem internalProjection_apply (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤) {i : ι} (x : Q i) :
    internalProjection hQi hQt i (x : M) = x :=
  Submodule.projectionOnto_apply_left _ x

/-- The projection onto `Q j` kills the elements of any other summand `Q i`. -/
theorem internalProjection_apply_eq_zero_of_mem_of_ne (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤)
    {i j : ι} (hij : i ≠ j) {x : M} (hx : x ∈ Q i) : internalProjection hQi hQt j x = 0 :=
  Submodule.projectionOnto_apply_of_mem_right _
    (le_iSup₂ (f := fun k (_ : k ≠ j) ↦ Q k) i hij hx)

/-- The projection onto `Q j` restricts to `0` on any other summand `Q i`.

This is the form `simp` can use: the summand index `i` is read off the type of `x`, whereas in
`TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne` it appears only in the hypotheses. -/
@[simp]
theorem internalProjection_apply_of_ne (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤) {i j : ι}
    (hij : i ≠ j) (x : Q i) : internalProjection hQi hQt j (x : M) = 0 :=
  internalProjection_apply_eq_zero_of_mem_of_ne hQi hQt hij x.property

/-- The projection onto `Q i` is surjective, being the identity on `Q i`. -/
theorem internalProjection_surjective (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤) (i : ι) :
    Function.Surjective (internalProjection hQi hQt i) :=
  Submodule.projectionOnto_surjective (hQi.isCompl_biSup_ne hQt i)

/-- The kernel of the projection onto `Q i` is the supremum of the other summands. -/
@[simp]
theorem ker_internalProjection (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤) (i : ι) :
    LinearMap.ker (internalProjection hQi hQt i) = ⨆ j, ⨆ (_ : j ≠ i), Q j :=
  Submodule.ker_projectionOnto _

/-- Over a finite index type the projections onto the summands sum to the identity.

The sum of the projections is a linear map agreeing with the identity on each summand, and the
summands span `M`. -/
theorem sum_coe_internalProjection [Fintype ι] (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤) (x : M) :
    ∑ i, ((internalProjection hQi hQt i x : M)) = x := by
  have hker : ∀ k : ι, Q k ≤ LinearMap.ker
      ((∑ i, (Q i).subtype ∘ₗ internalProjection hQi hQt i) - LinearMap.id) := by
    intro k y hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      Finset.sum_eq_single_of_mem k (Finset.mem_univ k), sub_eq_zero]
    · simp [internalProjection_apply_of_mem hQi hQt hy]
    · intro j _ hjk
      simp [internalProjection_apply_eq_zero_of_mem_of_ne hQi hQt (Ne.symm hjk) hy]
  have htop : (⊤ : Submodule A M) ≤ LinearMap.ker
      ((∑ i, (Q i).subtype ∘ₗ internalProjection hQi hQt i) - LinearMap.id) := by
    rw [← hQt]
    exact iSup_le hker
  have hx := htop (Submodule.mem_top (x := x))
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
    sub_eq_zero] at hx
  simpa using hx

/-- Moving a map by multiples of a vector `d` on none of its secant lines keeps it injective:
`x ↦ f x - a x • d` is injective for every coefficient function `a`. -/
theorem injective_sub_smul {α : Type*} {f : α → M} {d : M}
    (hsec : ∀ x y (c : A), f x - f y = c • d → x = y) (a : α → A) :
    Function.Injective fun x => f x - a x • d := by
  intro x y h
  dsimp only at h
  refine hsec x y (a x - a y) ?_
  calc f x - f y = (f x - a x • d) - (f y - a y • d) + (a x - a y) • d := by
        rw [sub_smul]
        abel
    _ = _ := by rw [h, sub_self, zero_add]

end TauCeti

namespace DirectSum.IsInternal

variable {A : Type u} {M : Type v} [Ring A] [AddCommGroup M] [Module A M]
variable {ι : Type w} [DecidableEq ι] {Q : ι → Submodule A M}

/-- The component supplied by the inverse of the canonical internal-direct-sum equivalence is the
projection onto that summand. -/
theorem coe_ofBijective_coeLinearMap_symm_apply_eq_internalProjection
    (h : DirectSum.IsInternal Q) (i : ι) (x : M) :
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap Q) h).symm x i : M) =
      (TauCeti.internalProjection h.submodule_iSupIndep h.submodule_iSup_eq_top i x : M) := by
  have hx : x ∈ ⨆ j, Q j := by
    rw [h.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem j y hy =>
      rcases eq_or_ne j i with rfl | hji
      · rw [h.ofBijective_coeLinearMap_of_mem hy,
          TauCeti.internalProjection_apply_of_mem h.submodule_iSupIndep
            h.submodule_iSup_eq_top hy]
      · rw [h.ofBijective_coeLinearMap_of_mem_ne hji hy,
          TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne h.submodule_iSupIndep
            h.submodule_iSup_eq_top hji hy]
  | zero => simp
  | add x y _ _ hx hy =>
      simpa only [map_add, DirectSum.add_apply, Submodule.coe_add] using
        congrArg₂ (fun a b ↦ a + b) hx hy

end DirectSum.IsInternal

namespace Submodule

variable {R : Type u} {V : Type v} {M : Type w} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

/-- The projection onto `p` along `q` is idempotent: it fixes each of its values. -/
@[simp]
theorem projection_projection {p q : Submodule R V} (h : IsCompl p q) (x : V) :
    p.projection q h (p.projection q h x) = p.projection q h x :=
  projection_apply_of_mem_left h (projection_apply_mem h x)

/-- The projection onto `p` along `q` vanishes on the values of the complementary projection onto
`q` along `p`. -/
@[simp]
theorem projection_projection_eq_zero {p q : Submodule R V} (h : IsCompl p q) (x : V) :
    p.projection q h (q.projection p h.symm x) = 0 :=
  projection_apply_of_mem_right h (projection_apply_mem h.symm x)

/-- A decomposition into the two complementary summands determines the first projection. -/
theorem projection_apply_eq_of_mem_of_sub_mem {p q : Submodule R V} (h : IsCompl p q)
    {v s : V} (hs : s ∈ p) (hu : v - s ∈ q) : p.projection q h v = s := by
  calc
    _ = p.projection q h ((v - s) + s) := by rw [sub_add_cancel]
    _ = s := by
      rw [map_add, projection_apply_of_mem_right _ hu, projection_apply_of_mem_left _ hs, zero_add]

/-- If `q ≤ q'`, the projection onto `p` along `q` maps `q'` into itself, since
`x - π x ∈ q ≤ q'`. -/
theorem projection_mem_of_le {p q q' : Submodule R V} (h : IsCompl p q) (hq : q ≤ q')
    {x : V} (hx : x ∈ q') : p.projection q h x ∈ q' :=
  (sub_mem_iff_right q' hx).mp (hq (sub_projection_mem h x))

/-- An additive homomorphism sending each summand into the corresponding summand
commutes with the projections onto the first summands. -/
theorem projection_map_apply_of_mem {R S M N : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {p q : Submodule R M} {p' q' : Submodule S N}
    (hpq : IsCompl p q) (hpq' : IsCompl p' q') (φ : M →+ N)
    (hp : ∀ x ∈ p, φ x ∈ p') (hq : ∀ x ∈ q, φ x ∈ q') (x : M) :
    p'.projection q' hpq' (φ x) = φ (p.projection q hpq x) := by
  have h := congrArg φ (projection_add_projection_eq_self hpq x)
  rw [map_add] at h
  have hp' := hp _ (projection_apply_mem hpq x)
  have hq' := hq _ (projection_apply_mem hpq.symm x)
  calc
    _ = p'.projection q' hpq' (φ (p.projection q hpq x) + φ (q.projection p hpq.symm x)) :=
      congrArg (p'.projection q' hpq') h.symm
    _ = _ := by
      rw [map_add, projection_apply_of_mem_left hpq' hp',
        projection_apply_of_mem_right hpq' hq', add_zero]

/-- A linear map vanishing on `F₀` is computed from its values on a basis `b` of a complement
`F₁` of `F₀`, through the coordinates of the projection onto `F₁`. -/
theorem apply_eq_sum_repr_projectionOnto {ι : Type*} [Fintype ι] {F₀ F₁ : Submodule R V}
    (hF : IsCompl F₀ F₁) (b : Module.Basis ι R F₁) (D : V →ₗ[R] M) (hD : ∀ φ : F₀, D φ = 0)
    (v : V) :
    D v = ∑ j, b.repr (F₁.projectionOnto F₀ hF.symm v) j • D (b j) := by
  have hpq : ((F₀.projectionOnto F₁ hF v : F₀) : V) + (F₁.projectionOnto F₀ hF.symm v : V) = v := by
    simpa using LinearMap.congr_fun (subtype_comp_projectionOnto_add_eq_id hF) v
  conv_lhs => rw [← hpq, map_add, hD, zero_add, ← b.sum_repr (F₁.projectionOnto F₀ hF.symm v)]
  simp only [coe_sum, coe_smul, map_sum, map_smul]

/-- The projection onto the kernel of a linear form `f` along the line spanned by a vector `v` with
`f v = 1` is `w ↦ w - f w • v`. -/
theorem projection_ker_span_singleton_apply {f : V →ₗ[R] R} {v : V} (hv : f v = 1)
    (h : IsCompl (LinearMap.ker f) (R ∙ v)) (w : V) :
    (LinearMap.ker f).projection (R ∙ v) h w = w - f w • v := by
  have hk : w - f w • v ∈ LinearMap.ker f := by simp [hv]
  conv_lhs => rw [← sub_add_cancel w (f w • v)]
  rw [map_add, projection_apply_of_mem_left h hk,
    projection_apply_of_mem_right h (smul_mem _ _ (mem_span_singleton_self v)), add_zero]

/-- If `p` is the line spanned by `r` and `q` is the kernel of a linear form `f`, the projection
onto `p` along `q` sends `w` to `c • r` for some `c`, and then `f w = c * f r`. -/
theorem exists_projection_eq_smul {p q : Submodule R V} (h : IsCompl p q) {f : V →ₗ[R] R}
    (hf : LinearMap.ker f = q) {r : V} (hp : p = R ∙ r) (w : V) :
    ∃ c : R, p.projection q h w = c • r ∧ f w = c * f r := by
  have hmem : p.projection q h w ∈ R ∙ r := hp ▸ projection_apply_mem h w
  obtain ⟨c, hc⟩ := mem_span_singleton.1 hmem
  have hq : w - p.projection q h w ∈ LinearMap.ker f := hf ▸ sub_projection_mem h w
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hq
  exact ⟨c, hc.symm, by rw [hq, ← hc, map_smul, smul_eq_mul]⟩

/-- For complements `F₀`, `F₁` and a submodule `N` over a scalar ring `S` acting through `R`, the
part `N ∩ F₀` of `N` lying in `F₀` lies in the projection of `N` onto `F₀` along `F₁`. -/
theorem comap_subtype_le_map_projectionOnto {S : Type*} [Semiring S] [Module S R] [Module S V]
    [IsScalarTower S R V] {F₀ F₁ : Submodule R V} (h : IsCompl F₀ F₁) (N : Submodule S V) :
    N.comap (F₀.subtype.restrictScalars S) ≤ N.map ((F₀.projectionOnto F₁ h).restrictScalars S) :=
  fun z hz ↦ ⟨z, hz, by simp⟩

/-- **Lifting maps along an injection from a direct summand.** Let `W` be a complemented submodule
of `M` and `j : P → N` an injective linear map. A linear map `g : M → N` that takes values in the
range of `j` on `W` agrees on `W` with `j ∘ f` for a linear map `f : M → P`. -/
theorem exists_forall_apply_eq_of_isComplemented {R M N P : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    {W : Submodule R M} (hW : IsComplemented W) {j : P →ₗ[R] N}
    (hj : Function.Injective j) {g : M →ₗ[R] N} (hg : ∀ w ∈ W, g w ∈ LinearMap.range j) :
    ∃ f : M →ₗ[R] P, ∀ w ∈ W, j (f w) = g w := by
  -- Lift `g` on `W` through `j` and extend the lift from the complemented submodule `W` to `M`.
  have hgW (w : W) : (g ∘ₗ W.subtype) w ∈ LinearMap.range j := hg w w.property
  obtain ⟨f, hf⟩ := LinearMap.surjective_comp_subtype_of_isComplemented hW
    ((g ∘ₗ W.subtype).codLift j hj hgW)
  refine ⟨f, fun w hw ↦ ?_⟩
  have h := LinearMap.congr_fun (LinearMap.comp_codLift (g ∘ₗ W.subtype) j hj hgW) ⟨w, hw⟩
  rwa [← hf] at h

end Submodule

/-- A functional normalized at a generator of a kernel splits off the kernel whenever
subtracting the corresponding multiple sends each vector of `S` into `P`. -/
theorem Submodule.isCompl_comap_ker_of_sub_smul_mem
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    {S : Submodule R M} (f : S →ₗ[R] N) {v : M} (hv : v ∈ S)
    (hz : ∀ x : S, f x = 0 ↔ (x : M) ∈ R ∙ v)
    (P : Submodule R M) (φ : M →ₗ[R] R) (hφ : φ v = 1)
    (hker : P ≤ LinearMap.ker φ) (hproj : ∀ u : S, (u : M) - φ u • v ∈ P) :
    IsCompl (P.comap S.subtype) (LinearMap.ker f) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hx hx0 ↦ ?_, codisjoint_iff.mpr ?_⟩
  · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp ((hz x).mp (LinearMap.mem_ker.mp hx0))
    have h0 : φ (x : M) = 0 := LinearMap.mem_ker.mp (hker (by simpa using hx))
    rw [← hk, map_smul, smul_eq_mul, hφ, mul_one] at h0
    rw [h0, zero_smul] at hk
    exact Subtype.ext hk.symm
  · refine eq_top_iff.mpr fun u _ ↦ Submodule.mem_sup.mpr
      ⟨u - φ u • ⟨v, hv⟩, by simpa using hproj u, φ u • ⟨v, hv⟩, ?_, sub_add_cancel _ _⟩
    exact LinearMap.mem_ker.mpr ((hz _).mpr (Submodule.mem_span_singleton.mpr ⟨φ u, by simp⟩))

namespace LinearMap.IsProj

variable {A M D : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M] [AddCommMonoid D]
  [Module A D] {N : Submodule A M} {p : M →ₗ[A] M}

/-- Let `p` be a projection onto a submodule `N`. Restriction to `N` identifies the linear maps `f`
on `M` with `f ∘ₗ p = f` with the linear maps on `N`. -/
def fixedSubmoduleLcompEquiv (hp : IsProj N p) :
    (LinearMap.lcomp A D p).fixedSubmodule ≃ₗ[A] (N →ₗ[A] D) where
  toFun f := f.val ∘ₗ N.subtype
  invFun l := ⟨l ∘ₗ hp.codRestrict, LinearMap.mem_fixedSubmodule_iff.2 <| LinearMap.ext fun x ↦
    congrArg l (Subtype.ext (hp.map_id (p x) (hp.map_mem x)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| LinearMap.ext fun x ↦
    LinearMap.congr_fun (LinearMap.mem_fixedSubmodule_iff.1 f.property) x
  right_inv l := LinearMap.ext fun x ↦ congrArg l (hp.codRestrict_apply_cod x)

/-- The equivalence restricts a map to `N`. -/
@[simp]
theorem fixedSubmoduleLcompEquiv_apply (hp : IsProj N p)
    (f : (LinearMap.lcomp A D p).fixedSubmodule) (x : N) :
    hp.fixedSubmoduleLcompEquiv f x = f.val x :=
  (rfl)

/-- The inverse equivalence composes a map on `N` with the projection. -/
@[simp]
theorem coe_fixedSubmoduleLcompEquiv_symm_apply (hp : IsProj N p) (l : N →ₗ[A] D) :
    (hp.fixedSubmoduleLcompEquiv.symm l : M →ₗ[A] D) = l ∘ₗ hp.codRestrict :=
  (rfl)

end LinearMap.IsProj

namespace LinearMap

variable {R : Type u} {V : Type v} {F : Type w} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup F] [Module R F]

/-- Composed with the injection `i`, the projection `linearProjOfIsCompl q i` onto the domain of
`i` along `q` is the projection onto the range of `i` along `q`. -/
theorem apply_linearProjOfIsCompl {q : Submodule R V} (i : F →ₗ[R] V) (hi : Function.Injective i)
    (h : IsCompl (range i) q) (x : V) :
    i (linearProjOfIsCompl q i hi h x) = (range i).projection q h x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply _)

variable (f : V →ₗ[R] F) (s : F →ₗ[R] V) (h : Function.RightInverse s f)

/-- **A linear map `f` with a linear section `s` splits its source** as the target times the kernel,
by `x ↦ (f x, x - s (f x))`. This is Mathlib's `Function.Exact.splitSurjectiveEquiv` for the exact
sequence `ker f → V → F`, with the target as the first factor. -/
noncomputable def equivProdKerOfRightInverse : V ≃ₗ[R] F × ker f :=
  ((exact_subtype_ker_map f).splitSurjectiveEquiv (ker f).injective_subtype
    ⟨s, LinearMap.ext h⟩).val ≪≫ₗ LinearEquiv.prodComm R (ker f) F

@[simp]
theorem equivProdKerOfRightInverse_symm_apply (x : F × ker f) :
    (equivProdKerOfRightInverse f s h).symm x = s x.1 + x.2 := by
  set E := (exact_subtype_ker_map f).splitSurjectiveEquiv (ker f).injective_subtype
  set e := (E ⟨s, LinearMap.ext h⟩).val
  -- The inverse of `E` sends a splitting `e` to the section `e.symm ∘ₗ inr`, by its definition.
  have hs : e.symm ∘ₗ inr R (ker f) F = s := congrArg Subtype.val (E.symm_apply_apply _)
  have hk : (ker f).subtype = e.symm ∘ₗ inl R (ker f) F := (E ⟨s, LinearMap.ext h⟩).property.1
  obtain ⟨y, z⟩ := x
  rw [equivProdKerOfRightInverse, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_prodComm, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
    show ((z, y) : ker f × F) = inl R _ F z + inr R _ F y by simp, map_add, add_comm]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun hs y) (LinearMap.congr_fun hk z).symm

@[simp]
theorem equivProdKerOfRightInverse_apply_fst (x : V) :
    (equivProdKerOfRightInverse f s h x).1 = f x :=
  (LinearMap.congr_fun ((exact_subtype_ker_map f).splitSurjectiveEquiv (ker f).injective_subtype
    ⟨s, LinearMap.ext h⟩).property.2 x).symm

@[simp]
theorem coe_equivProdKerOfRightInverse_apply_snd (x : V) :
    ((equivProdKerOfRightInverse f s h x).2 : V) = x - s (f x) := by
  have hx := (equivProdKerOfRightInverse f s h).symm_apply_apply x
  rw [equivProdKerOfRightInverse_symm_apply, equivProdKerOfRightInverse_apply_fst] at hx
  exact eq_sub_of_add_eq' hx

end LinearMap

/-- If every submodule has a complement, there is a linear map from `E` to `D`
that fixes each element of `D` and maps `Z` into `Z`. -/
theorem Submodule.exists_retraction_preserving {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [ComplementedLattice (Submodule R E)] (D Z : Submodule R E) :
    ∃ π : E →ₗ[R] D, π.comp D.subtype = LinearMap.id ∧ ∀ x ∈ Z, (π x).val ∈ Z := by
  obtain ⟨Q, hQ⟩ := exists_isCompl (D ⊓ Z)
  have hd : Disjoint (Z ⊓ Q) D := by
    apply Submodule.disjoint_def.mpr
    exact fun x hx hx' ↦ Submodule.disjoint_def.mp hQ.disjoint x ⟨hx', hx.1⟩ hx.2
  obtain ⟨L, hl, hc⟩ := hd.exists_isCompl
  refine ⟨D.projectionOnto L hc.symm, Submodule.projectionOnto_comp_subtype hc.symm, ?_⟩
  intro x hx
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ (D ⊓ Z) ⊔ Q by rw [hQ.sup_eq_top]; exact Submodule.mem_top)
  have hw' : w ∈ L := hl (show w ∈ Z ⊓ Q from ⟨by simpa using Z.sub_mem hx hv.2, hw⟩)
  rw [map_add, Submodule.projectionOnto_apply_of_mem_right hc.symm hw', add_zero,
    Submodule.projectionOnto_apply_of_mem_left hc.symm hv.1]
  exact hv.2
