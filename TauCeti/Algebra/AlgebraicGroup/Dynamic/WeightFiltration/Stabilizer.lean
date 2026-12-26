/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient

/-!
# The dynamic parabolic and Levi as stabilizers

Let `l` be a cocharacter of an affine group `G = Spec H` over a commutative semiring `R`, and let
`A` be a commutative `R`-algebra. A representation `V` of `G` has weight spaces `Vₙ` and a
decreasing filtration `Fᵃ V`, the sum of the `Vₙ` with `n ≥ a`.

* Points of the dynamic parabolic `P(l)(A)` preserve the scalar extension of every `Fᵃ V`, and
  points of the dynamic Levi `Z(l)(A)` preserve the scalar extension of every `Vₙ`. This holds
  for every representation.
* Both converses hold, and it is enough to test the regular representation `H`. If `H` is
  projective over `R`, for instance if `R` is a field, it is also enough to test the finite
  representations. More generally this holds if `H` is flat and each of its elements lies in a
  finite subcomodule.

The reason is that for `v` of weight `n`, the coefficient of `tʲ` in `l(t) g l(t)⁻¹ · v` is the
component of `g · v` of weight `n + j`. The parabolic is the locus where the coefficients with
`j < 0` vanish, and the Levi is the locus where those with `j ≠ 0` vanish.

## Main results

* `BialgHom.mapsTo_baseChange_biSup_cocharacterWeightSpace_of_coeff_conjugate_eq_zero`:
  preservation of a sum of weight spaces, from the vanishing of coefficients of the conjugate.
* `BialgHom.mapsTo_baseChange_weightFiltration_of_mem_parabolic` and
  `BialgHom.mapsTo_baseChange_cocharacterWeightSpace_of_mem_levi`: preservation on every
  representation.
* `BialgHom.map_endOfPoint_baseChange_weightFiltration_of_mem_parabolic` and
  `BialgHom.map_endOfPoint_baseChange_cocharacterWeightSpace_of_mem_levi`: these points map the
  submodules onto themselves.
* `BialgHom.map_weightFiltration_basePointsRepresentation_of_mem_parabolic`: a rational point of the
  parabolic maps each step of the filtration onto itself.
* `BialgHom.baseChange_cocharacterWeightProj_endOfPoint_of_mem_unipotent`: the dynamic unipotent
  subgroup acts trivially on the graded pieces of the weight filtration.
* `BialgHom.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_weightFiltration` and
  `BialgHom.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_cocharacterWeightSpace`:
  what preservation on a single representation says about its matrix coefficients.
* `BialgHom.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_self` and
  `BialgHom.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace_self`: detection on the
  regular representation.
* `BialgHom.mem_parabolic_iff_mapsTo_baseChange_weightFiltration` and
  `BialgHom.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace`: detection on finite
  representations. The versions with the suffix `_of_exists_mem` assume that `H` is flat and that
  each of its elements lies in a finite subcomodule.

## References

* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(b)(i)–(iii),
  pp. 550–551, for the reductive case.
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  [arXiv:1111.1981v4](https://arxiv.org/abs/1111.1981v4), Definitions 4.7–4.8.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

universe u v w

variable {R : Type u} {H : Type v} {A : Type w}
  [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommSemiring A] [Algebra R A]
  (l : H →ₐc[R] LaurentPolynomial R)

section Preservation

variable {g : WithConv (H →ₐ[R] A)} (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

variable {V} in
/-- If the coefficients of degree `j` in the conjugation family of `g` vanish, then for every
vector `v` of weight `n` the component of `g · v` of weight `n + j` is zero. -/
theorem baseChange_cocharacterWeightProj_endOfPoint_eq_zero_of_coeff_conjugate_eq_zero {j : ℤ}
    (hg : ∀ h, ((conjugate A l g).ofConv h).coeff j = 0) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    (l.cocharacterWeightProj V (n + j)).baseChange A
      (Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[R] v)) = 0 := by
  rw [l.baseChange_cocharacterWeightProj_endOfPoint_of_coeff_conjugate_eq (f := 0) hg hv]
  simp

/-- Let `I` be a set of weights such that the coefficient of degree `j` in the conjugation family
of `g` vanishes whenever some `n ∈ I` has `n + j ∉ I`. Then `g` preserves the scalar extension of
the sum of the weight spaces with weights in `I`. -/
theorem mapsTo_baseChange_biSup_cocharacterWeightSpace_of_coeff_conjugate_eq_zero {I : Set ℤ}
    (hg : ∀ n ∈ I, ∀ j, n + j ∉ I → ∀ h, ((conjugate A l g).ofConv h).coeff j = 0) :
    Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((⨆ n ∈ I, l.cocharacterWeightSpace V n).baseChange A)
      ((⨆ n ∈ I, l.cocharacterWeightSpace V n).baseChange A) := by
  set W := ⨆ n ∈ I, l.cocharacterWeightSpace V n
  rw [Set.mapsTo_iff_subset_preimage, ← Submodule.comap_coe, SetLike.coe_subset_coe,
    Submodule.baseChange_le_iff_le_comap]
  refine iSup₂_le fun n hn v hv ↦ ?_
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    Submodule.mem_comap]
  set z := Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[R] v) with hz
  -- It suffices to treat the weight components of `g · v` one at a time.
  obtain ⟨s, hs⟩ := (l.eventually_sum_cocharacterWeightProj_rTensor
    (TensorProduct.comm R A V z)).exists
  have hsum : ∑ m ∈ s, (l.cocharacterWeightProj V m).baseChange A z = z := by
    apply (TensorProduct.comm R A V).injective
    simp only [map_sum, LinearMap.baseChange_eq_lTensor, ← LinearMap.rTensor_comm, hs]
  rw [← hsum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases hm : m ∈ I
  · refine Submodule.baseChange_mono A (le_iSup₂_of_le m hm le_rfl) ?_
    rw [← range_cocharacterWeightProj, ← LinearMap.range_baseChange]
    exact LinearMap.mem_range_self _ z
  · have h := l.baseChange_cocharacterWeightProj_endOfPoint_eq_zero_of_coeff_conjugate_eq_zero
      (hg n hn (m - n) (by rwa [add_sub_cancel])) hv
    rw [add_sub_cancel, ← hz] at h
    rw [h]
    exact Submodule.zero_mem _

/-- Every point of the dynamic parabolic preserves each step of the weight filtration after
extension to its value algebra. -/
theorem mapsTo_baseChange_weightFiltration_of_mem_parabolic (hg : g ∈ parabolic A l) (a : ℤ) :
    Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.weightFiltration V a).baseChange A) ((l.weightFiltration V a).baseChange A) := by
  rw [weightFiltration_def]
  refine l.mapsTo_baseChange_biSup_cocharacterWeightSpace_of_coeff_conjugate_eq_zero V
    (I := Set.Ici a) fun n hn j hj h ↦ mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mp hg h j ?_
  rw [Set.mem_Ici] at hn hj
  omega

/-- Every rational point of the dynamic parabolic maps each step of the weight filtration onto
itself. -/
theorem map_weightFiltration_basePointsRepresentation_of_mem_parabolic
    {g : WithConv (H →ₐ[R] R)} (hg : g ∈ parabolic R l) (a : ℤ) :
    (l.weightFiltration V a).map (Comodule.basePointsRepresentation V g) =
      l.weightFiltration V a := by
  have hmem {g : WithConv (H →ₐ[R] R)} (hg : g ∈ parabolic R l) {v : V}
      (hv : v ∈ l.weightFiltration V a) :
      Comodule.basePointsRepresentation V g v ∈ l.weightFiltration V a := by
    rw [Comodule.basePointsRepresentation_apply]
    -- The isomorphism `R ⊗ V ≃ V` maps the scalar extension of the step into the step.
    have hlid : (l.weightFiltration V a).baseChange R ≤
        (l.weightFiltration V a).comap (TensorProduct.lid R V).toLinearMap := by
      rw [Submodule.baseChange_le_iff_le_comap]
      exact fun w hw ↦ by simpa using hw
    exact hlid (l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V hg a
      (Submodule.tmul_mem_baseChange_of_mem 1 hv))
  exact le_antisymm (Submodule.map_le_iff_le_comap.mpr fun v hv ↦ hmem hg hv) fun v hv ↦
    ⟨_, hmem (inv_mem hg) hv, Representation.self_inv_apply _ g v⟩

/-- Every point of the dynamic Levi preserves each weight space after extension to its value
algebra. -/
theorem mapsTo_baseChange_cocharacterWeightSpace_of_mem_levi (hg : g ∈ levi A l) (a : ℤ) :
    Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.cocharacterWeightSpace V a).baseChange A)
      ((l.cocharacterWeightSpace V a).baseChange A) := by
  have h := l.mapsTo_baseChange_biSup_cocharacterWeightSpace_of_coeff_conjugate_eq_zero V
    (g := g) (I := {a}) fun n hn j hj h ↦ mem_levi_iff_forall_coeff_conjugate_eq_zero.mp hg h j ?_
  · rwa [iSup_singleton] at h
  · rw [Set.mem_singleton_iff] at hn hj
    omega

/-- Every point of the dynamic parabolic maps the scalar extension of each step of the weight
filtration onto itself. -/
theorem map_endOfPoint_baseChange_weightFiltration_of_mem_parabolic (hg : g ∈ parabolic A l)
    (a : ℤ) :
    ((l.weightFiltration V a).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
      (l.weightFiltration V a).baseChange A :=
  (Comodule.map_endOfPoint_eq_iff_mapsTo V g _).mpr
    ⟨l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V hg a,
      l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V (inv_mem hg) a⟩

/-- Every point of the dynamic Levi maps the scalar extension of each weight space onto itself. -/
theorem map_endOfPoint_baseChange_cocharacterWeightSpace_of_mem_levi (hg : g ∈ levi A l) (a : ℤ) :
    ((l.cocharacterWeightSpace V a).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
      (l.cocharacterWeightSpace V a).baseChange A :=
  (Comodule.map_endOfPoint_eq_iff_mapsTo V g _).mpr
    ⟨l.mapsTo_baseChange_cocharacterWeightSpace_of_mem_levi V hg a,
      l.mapsTo_baseChange_cocharacterWeightSpace_of_mem_levi V (inv_mem hg) a⟩

variable {V} in
/-- **Points of the dynamic unipotent subgroup act trivially on the graded pieces of the weight
filtration.** On the scalar extension of the filtration step at `a`, a point `g` of `U(l)` does
not change the component of weight `a`. -/
theorem baseChange_cocharacterWeightProj_endOfPoint_of_mem_unipotent (hg : g ∈ unipotent A l)
    {a : ℤ} {x : A ⊗[R] V} (hx : x ∈ (l.weightFiltration V a).baseChange A) :
    (l.cocharacterWeightProj V a).baseChange A (Comodule.endOfPoint V g.ofConv x) =
      (l.cocharacterWeightProj V a).baseChange A x := by
  obtain ⟨hgP, hg1⟩ := mem_unipotent_iff.mp hg
  suffices h : (l.weightFiltration V a).baseChange A ≤
      LinearMap.eqLocus ((l.cocharacterWeightProj V a).baseChange A ∘ₗ
        Comodule.endOfPoint V g.ofConv) ((l.cocharacterWeightProj V a).baseChange A) from h hx
  rw [Submodule.baseChange_le_iff_le_comap, weightFiltration_def]
  refine iSup₂_le fun n hn v hv ↦ ?_
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  rcases hn.eq_or_lt with rfl | hlt
  · -- In weight `a`, the constant coefficient of the conjugate is the limit, which is trivial.
    have h0 (h : H) : ((conjugate A l g).ofConv h).coeff 0 =
        (Algebra.linearMap R A ∘ₗ Coalgebra.counit) h := by
      rw [← limit_apply_eq_coeff_conjugate ⟨g, hgP⟩, hg1, AlgHom.convOne_apply,
        LinearMap.comp_apply, Algebra.linearMap_apply]
    have h := l.baseChange_cocharacterWeightProj_endOfPoint_of_coeff_conjugate_eq h0 hv
    rw [add_zero, LinearMap.lTensor_comp_apply, Comodule.lTensor_counit_coact] at h
    simpa [l.cocharacterWeightProj_of_mem hv] using h
  · -- In higher weights, the coefficients of negative degree vanish.
    have h := l.baseChange_cocharacterWeightProj_endOfPoint_eq_zero_of_coeff_conjugate_eq_zero
      (fun h ↦ mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mp hgP h (a - n)
        (sub_neg.mpr hlt)) hv
    rw [add_sub_cancel] at h
    rw [h, l.cocharacterWeightProj_of_mem_of_ne hlt.ne hv, TensorProduct.tmul_zero]

end Preservation

section Detection

variable {g : WithConv (H →ₐ[R] A)}

section SingleComodule

variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- Suppose `g` preserves the scalar extensions of submodules `W n` of a comodule, where `W n`
contains the vectors of weight `n` and has no component of weight `n + j`. Then the coefficient of
degree `j` in the conjugation family of `g` vanishes on every matrix coefficient. -/
private theorem coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange {j : ℤ}
    {W : ℤ → Submodule R V} (hW : ∀ n, l.cocharacterWeightSpace V n ≤ W n)
    (hj : ∀ n, W n ≤ LinearMap.ker (l.cocharacterWeightProj V (n + j)))
    (hg : ∀ n, Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((W n).baseChange A) ((W n).baseChange A)) (φ : Module.Dual R V) (v : V) :
    ((conjugate A l g).ofConv (Comodule.matrixCoefficient φ v)).coeff j = 0 := by
  have hv : v ∈ ⨆ n, l.cocharacterWeightSpace V n :=
    l.iSup_cocharacterWeightSpace_eq_top V ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem n m hm =>
    have hker : (W n).baseChange A ≤
        LinearMap.ker ((l.cocharacterWeightProj V (n + j)).baseChange A) := by
      rw [Submodule.baseChange_le_iff_le_comap]
      intro y hy
      simp [LinearMap.mem_ker.mp (hj n hy)]
    have hz := hker (hg n (Submodule.tmul_mem_baseChange_of_mem (1 : A) (hW n hm)))
    rw [l.coeff_conjugate_matrixCoefficient_of_mem_cocharacterWeightSpace g φ hm j,
      LinearMap.mem_ker.mp hz, map_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Comodule.matrixCoefficient_add, map_add, AddMonoidAlgebra.coeff_add, add_apply, hx, hy,
      add_zero]

/-- If `g` preserves the scalar extension of every step of the weight filtration of a comodule,
then the conjugation family of `g` has no coefficients of negative degree on the matrix
coefficients of that comodule. -/
theorem coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_weightFiltration
    (hg : ∀ a, Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.weightFiltration V a).baseChange A) ((l.weightFiltration V a).baseChange A))
    (φ : Module.Dual R V) (v : V) {j : ℤ} (hj : j < 0) :
    ((conjugate A l g).ofConv (Comodule.matrixCoefficient φ v)).coeff j = 0 :=
  l.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange
    (fun _ ↦ l.cocharacterWeightSpace_le_weightFiltration V le_rfl)
    (fun n _ hm ↦ LinearMap.mem_ker.mpr
      (l.mem_weightFiltration_iff.mp hm _ (add_lt_of_neg_right n hj))) hg φ v

/-- If `g` preserves the scalar extension of every weight space of a comodule, then the conjugation
family of `g` has only a coefficient of degree zero on the matrix coefficients of that comodule. -/
theorem coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_cocharacterWeightSpace
    (hg : ∀ a, Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.cocharacterWeightSpace V a).baseChange A)
      ((l.cocharacterWeightSpace V a).baseChange A))
    (φ : Module.Dual R V) (v : V) {j : ℤ} (hj : j ≠ 0) :
    ((conjugate A l g).ofConv (Comodule.matrixCoefficient φ v)).coeff j = 0 :=
  l.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange (fun _ ↦ le_rfl)
    (fun _ _ hm ↦ LinearMap.mem_ker.mpr (l.cocharacterWeightProj_of_mem_of_ne (by omega) hm))
    hg φ v

end SingleComodule

/-- **The dynamic parabolic is the stabilizer of the weight filtration of the regular
representation.** A point lies in `P(l)` exactly when it preserves the scalar extension of every
step of the weight filtration of the regular comodule `H`. -/
theorem mem_parabolic_iff_mapsTo_baseChange_weightFiltration_self :
    g ∈ parabolic A l ↔ ∀ a : ℤ, Set.MapsTo (Comodule.endOfPoint H g.ofConv)
      ((l.weightFiltration H a).baseChange A) ((l.weightFiltration H a).baseChange A) := by
  refine ⟨l.mapsTo_baseChange_weightFiltration_of_mem_parabolic H, fun hg ↦ ?_⟩
  rw [mem_parabolic_iff_forall_coeff_conjugate_eq_zero]
  intro h j hj
  simpa using l.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_weightFiltration
    hg Coalgebra.counit h hj

/-- **The dynamic Levi is the stabilizer of the weight grading of the regular representation.** A
point lies in `Z(l)` exactly when it preserves the scalar extension of every weight space of the
regular comodule `H`. -/
theorem mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace_self :
    g ∈ levi A l ↔ ∀ a : ℤ, Set.MapsTo (Comodule.endOfPoint H g.ofConv)
      ((l.cocharacterWeightSpace H a).baseChange A)
      ((l.cocharacterWeightSpace H a).baseChange A) := by
  refine ⟨l.mapsTo_baseChange_cocharacterWeightSpace_of_mem_levi H, fun hg ↦ ?_⟩
  rw [mem_levi_iff_forall_coeff_conjugate_eq_zero]
  intro h j hj
  simpa using
    l.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_cocharacterWeightSpace hg
      Coalgebra.counit h hj

/-- Suppose that the coordinate algebra is flat over the base and that each of its elements lies in
a finite subcomodule. Then a point lies in `P(l)` exactly when it preserves the scalar extension of
every step of the filtration of every finite comodule. -/
theorem mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_exists_mem
    [Module.Flat R H]
    (hH : ∀ h : H, ∃ N : Subcomodule R H H, Module.Finite R N.toSubmodule ∧ h ∈ N) :
    g ∈ parabolic A l ↔ ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      Set.MapsTo (Comodule.endOfPoint M g.ofConv)
        ((l.weightFiltration M a).baseChange A) ((l.weightFiltration M a).baseChange A) := by
  refine ⟨fun hg M ↦ l.mapsTo_baseChange_weightFiltration_of_mem_parabolic M hg, fun hg ↦ ?_⟩
  rw [mem_parabolic_iff_forall_coeff_conjugate_eq_zero]
  intro h j hj
  obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq_of_exists_mem (hH h)
  exact l.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_weightFiltration
    (hg M) φ m hj

/-- **The dynamic parabolic is the stabilizer of the weight filtrations of finite
representations.** If the coordinate algebra is projective over the base, a point lies in `P(l)`
exactly when it preserves the scalar extension of every step of the filtration of every finite
comodule. -/
theorem mem_parabolic_iff_mapsTo_baseChange_weightFiltration [Module.Projective R H] :
    g ∈ parabolic A l ↔ ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      Set.MapsTo (Comodule.endOfPoint M g.ofConv)
        ((l.weightFiltration M a).baseChange A) ((l.weightFiltration M a).baseChange A) :=
  l.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem

/-- Suppose that the coordinate algebra is flat over the base and that each of its elements lies in
a finite subcomodule. Then a point lies in `Z(l)` exactly when it preserves the scalar extension of
every weight space of every finite comodule. -/
theorem mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace_of_exists_mem
    [Module.Flat R H]
    (hH : ∀ h : H, ∃ N : Subcomodule R H H, Module.Finite R N.toSubmodule ∧ h ∈ N) :
    g ∈ levi A l ↔ ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      Set.MapsTo (Comodule.endOfPoint M g.ofConv)
        ((l.cocharacterWeightSpace M a).baseChange A)
        ((l.cocharacterWeightSpace M a).baseChange A) := by
  refine ⟨fun hg M ↦ l.mapsTo_baseChange_cocharacterWeightSpace_of_mem_levi M hg, fun hg ↦ ?_⟩
  rw [mem_levi_iff_forall_coeff_conjugate_eq_zero]
  intro h j hj
  obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq_of_exists_mem (hH h)
  exact l.coeff_conjugate_matrixCoefficient_eq_zero_of_mapsTo_baseChange_cocharacterWeightSpace
    (hg M) φ m hj

/-- **The dynamic Levi is the stabilizer of the weight gradings of finite representations.** If the
coordinate algebra is projective over the base, a point lies in `Z(l)` exactly when it preserves
the scalar extension of every weight space of every finite comodule. -/
theorem mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace [Module.Projective R H] :
    g ∈ levi A l ↔ ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      Set.MapsTo (Comodule.endOfPoint M g.ofConv)
        ((l.cocharacterWeightSpace M a).baseChange A)
        ((l.cocharacterWeightSpace M a).baseChange A) :=
  l.mem_levi_iff_mapsTo_baseChange_cocharacterWeightSpace_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem

end Detection

end BialgHom
