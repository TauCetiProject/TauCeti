/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Weight
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Basic
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.Order.SupIndep
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The Newton morphism of a point

Let `H` be the coordinate ring of an affine group `G` over a field `E`, let `L` be a field over `E`
with an `E`-algebra endomorphism `σ`, and let `b ∈ G(L)`. For a representation `V` of `G`, the point
`b` gives the `σ`-semilinear endomorphism `b ∘ (σ ⊗ id)` of `L ⊗[E] V`
(`TauCeti.Comodule.semilinearEndOfPoint`), and with it the slope spaces of `L ⊗[E] V` with respect
to a fixed `π ∈ L` (`LinearMap.slopeSpace`). In Kottwitz's setting these decompose every `L ⊗[E] V`,
compatibly with tensor products, and the slope decompositions come from a unique homomorphism `ν_b :
D → G_L` from the slope protorus `D`, whose characters are the rational numbers: the *Newton*, or
*slope*, morphism of `b`.

This file constructs `ν_b`, on coordinate rings, from the slope decomposition of the regular
representation alone. On `L ⊗[E] H` the semilinear endomorphism is multiplicative, so its slope
spaces are the pieces of a grading by `ℚ`, and `ν_b` sends a function `x` of slope `q` to
`ε(x) [q]`, where `ε` is the counit and `[q]` the character of `D` attached to `q`. To see that this
is a homomorphism of groups, let `x ∈ L ⊗[E] V` have slope `q`. Every matrix coefficient of `x`
against a functional on `V` is a function of slope `q`, since functionals on `V` give morphisms of
representations from `V` to the regular one. So `x` has weight `q` for `ν_b`. For `V = H`, this is
the compatibility of `ν_b` with the comultiplication. The slope spaces of every `L ⊗[E] V` span,
since the coaction embeds `V` into a sum of copies of `H`, so they are the weight spaces of `ν_b`.

The only hypotheses are that `σ` fixes `π ≠ 0` and that `L ⊗[E] H` is the internal direct sum of its
slope spaces. They hold over the completed maximal unramified extension of a nonarchimedean local
field; see `TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Existence`.

## Main definitions

* `TauCeti.SlopeProtorus.newtonHom`: the Newton morphism `ν_b`, as a morphism of bialgebras from
  `L ⊗[E] H` to the coordinate ring `L[ℚ]` of the slope protorus.

## Main results

* `TauCeti.SlopeProtorus.newtonHom_congr`: equal points have the same Newton morphism.
* `TauCeti.SlopeProtorus.slopeSpace_le_weightSpace_newtonHom`,
  `TauCeti.SlopeProtorus.weightSpace_newtonHom`: vectors of slope `q` in `L ⊗[E] V` have weight `q`
  for `ν_b`, and conversely.
* `newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top` in the namespace
  `TauCeti.SlopeProtorus`: `ν_b` is trivial exactly when the slope space of slope `0` of the
  regular representation is everything.
* `TauCeti.SlopeProtorus.hasNewtonSlopes_of_forall_mem_weightSpace_newtonHom`: the weights of a
  basis of weight vectors for `ν_b` are the Newton slopes.
* `TauCeti.SlopeProtorus.hasNewtonSlopes_of_newtonHom_eq`: if `ν_b` is the composite of `ν : X → ℚ`
  with a homomorphism `D(X) → G`, the Newton slopes in a representation are the slopes `ν x` of its
  weights `x` for `D(X)`.
* `TauCeti.SlopeProtorus.eq_newtonHom`: `ν_b` is the only homomorphism for which the functions of
  slope `q` on `G_L` have weight `q`, for every `q`.
* `TauCeti.SlopeProtorus.newtonHom_mapDomain_apply`, `TauCeti.SlopeProtorus.newtonHom_comp_map`:
  `ν_b` is functorial in the group.
* `TauCeti.SlopeProtorus.newtonHom_pow`: `ν_{b ^ n} = n ν_b` if the group is commutative.
* `TauCeti.SlopeProtorus.newtonHom_mapValue_rTensor`: `ν_b` is natural in the field `L`. In
  particular `ν_{σ(b)} = σ(ν_b)`.
* `TauCeti.SlopeProtorus.exists_monoidAlgebraBaseChange_eq_newtonHom_iff`: if `E` is the fixed field
  of `σ`, then `ν_b` is defined over `E` exactly when `ν_{σ(b)} = ν_b`.
* `TauCeti.SlopeProtorus.mul_mapValue_newtonHom_apply`: the values of a translate `γ ν_b(u)` of the
  Newton morphism at functions of slope `q`.
* `TauCeti.SlopeProtorus.newtonHom_mul_mul_mapValue_inv`: `ν_{g b σ(g)⁻¹} = g ν_b g⁻¹`.
* `TauCeti.SlopeProtorus.newtonHom_mapValue_eq_comp_pointConjugationBialgEquiv_inv`:
  `ν_{σ(b)} = b⁻¹ ν_b b`.
* `TauCeti.SlopeProtorus.newtonHom_comp_pointConjugationBialgEquiv_of_mul_mul_mapValue_inv_eq`:
  an element `g` with `g b σ(g)⁻¹ = b` centralizes `ν_b`.
* `TauCeti.SlopeProtorus.newtonHom_one_tmul_of_isGroupLikeElem`: if a character `χ` of `G` satisfies
  `σ(u) χ(b) u⁻¹ = π ^ m` for some `u ≠ 0`, then `χ ∘ ν_b` is the character of slope `m`.
* `TauCeti.SlopeProtorus.cocharacterWeightSpace_eq_iSup_slopeSpace`: the weight spaces of a
  cocharacter `r ν_b` in terms of slope spaces.
* `TauCeti.SlopeProtorus.slopeSpace_le_cocharacterWeightSpace_floor`: vectors of slope `q` have
  weight `⌊q r⌋` for a cocharacter `r ν_b`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
* M. Rapoport, M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), §1.
-/

public section

open Module Multiplicative WithConv
open scoped DirectSum TensorProduct

namespace TauCeti.SlopeProtorus

variable {E L H : Type*} [Field E] [Field L] [Algebra E L] [Semiring H]

section Bialgebra

variable [Bialgebra E H] {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {π : L}

/-- The grading of `L ⊗[E] H` by slopes, if it is the direct sum of its slope spaces. -/
private noncomputable abbrev slopeGradedAlgebra (hπ : π ≠ 0) (hσπ : σ π = π)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) :
    GradedAlgebra ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π) :=
  letI := LinearMap.gradedMonoid_slopeSpace (Φ := Comodule.semilinearEndOfPoint H σ b) hσπ hπ
    (Comodule.isRightComoduleAlgebra_regular.semilinearEndOfPoint_one σ b)
    (Comodule.isRightComoduleAlgebra_regular.semilinearEndOfPoint_mul σ b)
  letI := h.chooseDecomposition
  { }

/-- The algebra homomorphism underlying `newtonHom`. -/
private noncomputable def newtonAlgHom (hπ : π ≠ 0) (hσπ : σ π = π)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) :
    L ⊗[E] H →ₐ[L] CoordinateRing L :=
  letI 𝒜 := (Comodule.semilinearEndOfPoint H σ b).slopeSpace π
  letI : GradedAlgebra 𝒜 := slopeGradedAlgebra hπ hσπ h
  (DirectSum.toAlgebra L (fun q ↦ 𝒜 q)
    (fun q ↦ (MonoidAlgebra.lsingle (ofAdd q)) ∘ₗ Coalgebra.counit ∘ₗ (𝒜 q).subtype)
    (by simp [MonoidAlgebra.one_def]) (by simp [MonoidAlgebra.single_mul_single])).comp
    (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom

private theorem newtonAlgHom_apply_of_mem (hπ : π ≠ 0) (hσπ : σ π = π)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) {q : ℚ}
    {x : L ⊗[E] H} (hx : x ∈ (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q) :
    newtonAlgHom hπ hσπ h x = MonoidAlgebra.single (ofAdd q) (Coalgebra.counit x) := by
  let 𝒜 := (Comodule.semilinearEndOfPoint H σ b).slopeSpace π
  let : GradedAlgebra 𝒜 := slopeGradedAlgebra hπ hσπ h
  have hdec : DirectSum.decompose 𝒜 x = DirectSum.of (fun q ↦ 𝒜 q) q ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem 𝒜 hx
  rw [newtonAlgHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, DirectSum.decomposeAlgEquiv_apply,
    hdec, DirectSum.toAlgebra_apply]
  refine (DirectSum.toSemiring_of (A := fun q ↦ 𝒜 q) _ _ _ q ⟨x, hx⟩).trans ?_
  simp

variable {V : Type*} [AddCommMonoid V] [Module E V] [Comodule E H V]

attribute [local instance] Comodule.baseChange

/-- The key computation: a vector of slope `q` in `L ⊗[E] V` has weight `q` for the algebra
homomorphism underlying `newtonHom`. -/
private theorem lTensor_newtonAlgHom_coact (hπ : π ≠ 0) (hσπ : σ π = π)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) {q : ℚ}
    {x : L ⊗[E] V} (hx : x ∈ (Comodule.semilinearEndOfPoint V σ b).slopeSpace π q) :
    (newtonAlgHom hπ hσπ h).toLinearMap.lTensor (L ⊗[E] V)
        (Comodule.coact (R := L) (C := L ⊗[E] H) x) =
      x ⊗ₜ[L] MonoidAlgebra.single (ofAdd q) 1 := by
  have : Module.Projective E V :=
    let := Module.addCommMonoidToAddCommGroup E (M := V)
    inferInstance
  -- It suffices to contract with the scalar extension of each functional `φ` on `V`.
  refine TauCeti.Module.Dual.eq_of_rTensor_baseChange_eq fun φ ↦
    (TensorProduct.lid L _).injective ?_
  -- The matrix coefficient of `x` against `φ` has slope `q`, as `φ` defines a morphism of comodules
  -- from `V` to `H`.
  have hmem : Comodule.matrixCoefficient (C := L ⊗[E] H) (Module.Dual.baseChange L φ) x ∈
      (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q := by
    rw [Comodule.matrixCoefficient_baseChange, ← Comodule.matrixCoefficientHom_toLinearMap]
    exact LinearMap.map_mem_slopeSpace _ (Comodule.baseChange_semilinearEndOfPoint σ
      (Comodule.matrixCoefficientHom (C := H) φ) b) hx
  have hν := newtonAlgHom_apply_of_mem hπ hσπ h hmem
  rw [Comodule.counit_matrixCoefficient] at hν
  -- The contraction of `(id ⊗ ν)(ρ x)` with `φ` is `ν` of that matrix coefficient: the maps `ν` and
  -- `φ` act on different factors, so `φ` may be applied first.
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, LinearMap.lid_lTensor_apply, AlgHom.toLinearMap_apply,
    LinearMap.rTensor_def, ← Comodule.matrixCoefficient_def, hν]
  simp [MonoidAlgebra.smul_single]

/-- The algebra homomorphism underlying `newtonHom` is compatible with the comultiplication on
functions of slope `q`: this is `lTensor_newtonAlgHom_coact` for the regular comodule. -/
private theorem map_newtonAlgHom_comul (hπ : π ≠ 0) (hσπ : σ π = π)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) {q : ℚ}
    {x : L ⊗[E] H} (hx : x ∈ (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q) :
    Algebra.TensorProduct.map (newtonAlgHom hπ hσπ h) (newtonAlgHom hπ hσπ h)
        (Coalgebra.comul (R := L) x) = Coalgebra.comul (R := L) (newtonAlgHom hπ hσπ h x) := by
  let ν := newtonAlgHom hπ hσπ h
  have hx' := lTensor_newtonAlgHom_coact hπ hσπ h hx
  rw [Comodule.baseChange_self, Comodule.instSelf_coact] at hx'
  calc
    Algebra.TensorProduct.map ν ν (Coalgebra.comul (R := L) x)
    _ = ν.toLinearMap.rTensor _ (ν.toLinearMap.lTensor _ (Coalgebra.comul (R := L) x)) := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← TensorProduct.AlgebraTensorModule.map_eq, ← Algebra.TensorProduct.toLinearMap_map,
        AlgHom.toLinearMap_apply]
    _ = ν x ⊗ₜ MonoidAlgebra.single (ofAdd q) 1 := by
      rw [hx', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    _ = Coalgebra.comul (R := L) (ν x) := by
      have hν : ν x = Coalgebra.counit (R := L) x • MonoidAlgebra.single (ofAdd q) 1 := by
        simp [ν, newtonAlgHom_apply_of_mem hπ hσπ h hx]
      rw [hν, map_smul, MonoidAlgebra.comul_single, ← TensorProduct.smul_tmul']
      simp

/-- **The Newton morphism** `ν_b : D → G_L` of a point `b ∈ G(L)`, as a morphism from the coordinate
ring `L ⊗[E] H` of `G_L` to that of the slope protorus `D`. It sends a function `x` of slope `q` for
the semilinear endomorphism `b ∘ (σ ⊗ id)` of `L ⊗[E] H` to `ε(x) [q]`, where `ε` is the counit.
It is defined whenever `σ` fixes `π ≠ 0` and `L ⊗[E] H` is the direct sum of its slope spaces. -/
noncomputable def newtonHom (hπ : π ≠ 0) (hσπ : σ π = π)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) :
    L ⊗[E] H →ₐc[L] CoordinateRing L :=
  .ofAlgHom (newtonAlgHom hπ hσπ h)
    (Submodule.hom_ext_of_iSup_eq_top h.submodule_iSup_eq_top fun q x hx ↦ by
      simp [newtonAlgHom_apply_of_mem hπ hσπ h hx])
    (Submodule.hom_ext_of_iSup_eq_top h.submodule_iSup_eq_top fun _ _ hx ↦
      map_newtonAlgHom_comul hπ hσπ h hx)

variable (hπ : π ≠ 0) (hσπ : σ π = π)
  (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) {q : ℚ}

private theorem newtonHom_toLinearMap :
    (newtonHom hπ hσπ h).toCoalgHom.toLinearMap = (newtonAlgHom hπ hσπ h).toLinearMap :=
  LinearMap.ext (BialgHom.ofAlgHom_apply _ _ _)

/-- `newtonHom` depends only on the point `b`, not on the proof `h`. -/
theorem newtonHom_congr {b' : WithConv (H →ₐ[E] L)} (hb : b' = b)
    (h' : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b').slopeSpace π)) :
    newtonHom hπ hσπ h' = newtonHom hπ hσπ h := by
  subst hb
  rfl

/-- The Newton morphism sends a function `x` of slope `q` to `ε(x) [q]`. -/
theorem newtonHom_apply_of_mem {x : L ⊗[E] H}
    (hx : x ∈ (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q) :
    newtonHom hπ hσπ h x = MonoidAlgebra.single (ofAdd q) (Coalgebra.counit x) :=
  (BialgHom.ofAlgHom_apply _ _ _ x).trans (newtonAlgHom_apply_of_mem hπ hσπ h hx)

variable (V) in
/-- **Slopes are weights of the Newton morphism**: for every representation `V`, the vectors of
slope `q` in `L ⊗[E] V` have weight `q` for `ν_b`. -/
theorem slopeSpace_le_weightSpace_newtonHom (q : ℚ) :
    (Comodule.semilinearEndOfPoint V σ b).slopeSpace π q ≤
      DiagonalizableGroup.weightSpace (L ⊗[E] V) (newtonHom hπ hσπ h).toCoalgHom (ofAdd q) := by
  intro x hx
  rw [DiagonalizableGroup.mem_weightSpace, newtonHom_toLinearMap, ← LinearMap.lTensor_def]
  exact lTensor_newtonAlgHom_coact hπ hσπ h hx

variable (V) in
/-- **The Newton morphism induces the slope decomposition of every representation**: the `q`-weight
space of `L ⊗[E] V` for `ν_b` is the slope space of slope `q`. -/
theorem weightSpace_newtonHom (q : ℚ) :
    DiagonalizableGroup.weightSpace (L ⊗[E] V) (newtonHom hπ hσπ h).toCoalgHom (ofAdd q) =
      (Comodule.semilinearEndOfPoint V σ b).slopeSpace π q := by
  have hV := Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular (V := V) hσπ
    h.submodule_iSup_eq_top
  let := Module.addCommMonoidToAddCommGroup L (M := L ⊗[E] V)
  let : DecidableEq (Multiplicative ℚ) := Classical.decEq _
  have hind := (DiagonalizableGroup.isInternal_weightSpace (L ⊗[E] V)
    (newtonHom hπ hσπ h).toCoalgHom).submodule_iSupIndep.comp ofAdd.injective
  simpa only [hV, top_inf_eq, Function.comp_apply] using
    hind.iSup_inf_eq_of_le (slopeSpace_le_weightSpace_newtonHom V hπ hσπ h) q

/-- **The Newton morphism is trivial exactly when the slope space of slope `0` of the regular
representation is everything.** -/
theorem newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top :
    newtonHom hπ hσπ h =
        (Bialgebra.unitBialgHom L (CoordinateRing L)).comp
          (Bialgebra.counitBialgHom L (L ⊗[E] H)) ↔
      (Comodule.semilinearEndOfPoint H σ b).slopeSpace π 0 = ⊤ := by
  rw [← weightSpace_newtonHom H hπ hσπ h, ofAdd_zero, Comodule.baseChange_self,
    DiagonalizableGroup.weightSpace_self_one_eq_top_iff]

/-- **Translates of the Newton morphism.** Let `B` be a commutative `L`-algebra, `γ ∈ G(B)` and
`u ∈ D(B)`. The value at a function `x` of slope `q` of the product `γ ν_b(u)` is `γ(x) u(q)`. -/
theorem mul_mapValue_newtonHom_apply {B : Type*} [CommSemiring B] [Algebra L B]
    (γ : WithConv (L ⊗[E] H →ₐ[L] B)) (u : CoordinateRing L →ₐ[L] B) {x : L ⊗[E] H}
    (hx : x ∈ (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q) :
    (γ * AlgHom.mapValue u (toConv (newtonHom hπ hσπ h : L ⊗[E] H →ₐ[L] CoordinateRing L))).ofConv
      x = γ.ofConv x * u (MonoidAlgebra.single (ofAdd q) 1) := by
  have hw := DiagonalizableGroup.mem_weightSpace.1
    (slopeSpace_le_weightSpace_newtonHom H hπ hσπ h q hx)
  rw [Comodule.baseChange_self, Comodule.instSelf_coact,
    BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap, ← LinearMap.lTensor_def] at hw
  rw [AlgHom.mapValue_apply, ofConv_toConv, ← toConv_ofConv γ, AlgHom.convMul_toConv_comp_apply, hw,
    Algebra.TensorProduct.lift_tmul, ofConv_toConv]

/-- **Newton slopes from the Newton morphism.** If `L ⊗[E] V` has a finite basis of vectors of
weights `s i` for `ν_b`, then the `s i` are the Newton slopes of the semilinear endomorphism
`b ∘ (σ ⊗ id)` of `L ⊗[E] V`. -/
theorem hasNewtonSlopes_of_forall_mem_weightSpace_newtonHom {V ι : Type*} [AddCommGroup V]
    [Module E V] [Comodule E H V] [Finite ι] (e : Module.Basis ι L (L ⊗[E] V)) {s : ι → ℚ}
    (he : ∀ i, e i ∈
      DiagonalizableGroup.weightSpace (L ⊗[E] V) (newtonHom hπ hσπ h).toCoalgHom (ofAdd (s i))) :
    (Comodule.semilinearEndOfPoint V σ b).HasNewtonSlopes π s := by
  have := Module.Finite.of_basis e
  obtain ⟨t, ht⟩ := LinearMap.exists_hasNewtonSlopes_of_iSup_slopeSpace_eq_top
    (Φ := Comodule.semilinearEndOfPoint V σ b) hσπ <|
      Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular hσπ h.submodule_iSup_eq_top
  obtain ⟨e', r, a, hr, ha, he'⟩ := LinearMap.hasNewtonSlopes_iff.1 ht
  have hmem (j) := slopeSpace_le_weightSpace_newtonHom V hπ hσπ h (t j)
    (LinearMap.mem_slopeSpace_of_iterate_eq hr (ha j) (he' j))
  -- The weights of two bases of weight vectors agree up to a permutation.
  simp only [DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace] at he hmem
  let : Comodule L (MonoidAlgebra L (Multiplicative ℚ)) (L ⊗[E] V) :=
    Comodule.Corestrict (M := L ⊗[E] V) (newtonHom hπ hσπ h).toCoalgHom
  obtain ⟨ε, hε⟩ := e.exists_equiv_comoduleWeight_eq he e' hmem 1 fun _ ↦ by
    rw [Equiv.Perm.one_apply]
  simp only [Equiv.Perm.one_apply] at hε
  exact (funext fun i ↦ ofAdd.injective (hε i) : t ∘ ε = s) ▸ ht.comp_equiv ε

/-- **Newton slopes from the weights of a diagonalizable group.** Let the Newton morphism of `b` be
the composite of `ν : X → ℚ` with the homomorphism `D(X) → G` given by `f`. If a representation `V`
of `G` has a basis of vectors of weights `wt i` for `D(X)`, then the slopes `ν (wt i)` are the
Newton slopes of the semilinear endomorphism `b ∘ (σ ⊗ id)` of `L ⊗[E] V`. -/
theorem hasNewtonSlopes_of_newtonHom_eq {V X ι : Type*} [AddCommGroup V] [Module E V]
    [Comodule E H V] [AddCommMonoid X] [Finite ι] {f : H →ₐc[E] MonoidAlgebra E (Multiplicative X)}
    {ν : X →+ ℚ}
    (hν : newtonHom hπ hσπ h = ((toDiagonalizable E ν).comp f).monoidAlgebraBaseChange L)
    (e : Module.Basis ι E V) {wt : ι → Multiplicative X}
    (he : ∀ i, e i ∈ DiagonalizableGroup.weightSpace V f.toCoalgHom (wt i)) :
    (Comodule.semilinearEndOfPoint V σ b).HasNewtonSlopes π fun i ↦ ν (wt i).toAdd := by
  refine hasNewtonSlopes_of_forall_mem_weightSpace_newtonHom hπ hσπ h (e.baseChange L) fun i ↦ ?_
  rw [hν, DiagonalizableGroup.weightSpace_monoidAlgebraBaseChange, Module.Basis.baseChange_apply]
  exact Submodule.tmul_mem_baseChange_of_mem _
    (weightSpace_le_weightSpace_toDiagonalizable_comp V f ν _ (he i))

/-- **Uniqueness of the Newton morphism**: `ν_b` is the only homomorphism `ν : D → G_L` such that
the functions of slope `q` have weight `q` for `ν`. Only the regular representation is needed. -/
theorem eq_newtonHom {ν : L ⊗[E] H →ₐc[L] CoordinateRing L}
    (hν : ∀ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q ≤
      DiagonalizableGroup.weightSpace (L ⊗[E] H) ν.toCoalgHom (ofAdd q)) :
    ν = newtonHom hπ hσπ h := by
  refine Submodule.hom_ext_of_iSup_eq_top h.submodule_iSup_eq_top fun q x hx ↦ ?_
  have hx' := hν q hx
  rw [Comodule.baseChange_self] at hx'
  rw [← BialgHom.toCoalgHom_apply,
    DiagonalizableGroup.map_eq_counit_smul_single_of_mem_weightSpace _ hx',
    newtonHom_apply_of_mem hπ hσπ h hx]
  simp

/-- **Functoriality of the Newton morphism**: for a morphism `f` of coordinate rings, that is, a
homomorphism of affine groups in the opposite direction, the Newton morphism of the image `b ∘ f` of
`b` is the composite of the Newton morphism of `b` with the scalar extension of `f`. -/
theorem newtonHom_comp_map {H' : Type*} [Semiring H'] [Bialgebra E H'] (f : H' →ₐc[E] H)
    (h' : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H' σ (BialgHom.mapDomain f b)).slopeSpace π)) :
    (newtonHom hπ hσπ h).comp (Bialgebra.TensorProduct.map (BialgHom.id L L) f) =
      newtonHom hπ hσπ h' := by
  refine Submodule.hom_ext_of_iSup_eq_top h'.submodule_iSup_eq_top fun q x hx ↦ ?_
  have hx' := LinearMap.map_mem_slopeSpace _ (f.baseChange_semilinearEndOfPoint_regular σ b) hx
  have hf : f.toLinearMap = (f : H' →ₗ[E] H) := LinearMap.ext (BialgHom.toCoalgHom_apply f)
  rw [hf, ← BialgHom.coe_tensorProduct_map_id] at hx'
  rw [BialgHom.comp_apply, newtonHom_apply_of_mem hπ hσπ h hx', newtonHom_apply_of_mem hπ hσπ h' hx,
    CoalgHomClass.counit_comp_apply]

/-- **The Newton morphism of a power**, for a commutative group: `ν_{b ^ n} = n ν_b`. -/
theorem newtonHom_pow {H : Type*} [CommSemiring H] [Bialgebra E H] [Coalgebra.IsCocomm E H]
    {b : WithConv (H →ₐ[E] L)}
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) (n : ℕ)
    (h' : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ (b ^ n)).slopeSpace π)) :
    newtonHom hπ hσπ h' = (scale L n).comp (newtonHom hπ hσπ h) := by
  have hb := BialgHom.mapDomain_id_pow n b
  refine toConv_injective (BialgHom.convToAlgHom_injective ?_)
  rw [← newtonHom_congr hπ hσπ h' hb (hb ▸ h'), ← newtonHom_comp_map hπ hσπ h,
    BialgHom.comp_tensorProduct_map_id_pow, map_pow, BialgHom.convToAlgHom_apply,
    BialgHom.convToAlgHom_apply]
  exact (toConv_scale_natCast_comp L _ n).symm

/-- **Functoriality of the Newton morphism**, on elements. -/
theorem newtonHom_mapDomain_apply {H' : Type*} [Semiring H'] [Bialgebra E H'] (f : H' →ₐc[E] H)
    (h' : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H' σ (BialgHom.mapDomain f b)).slopeSpace π))
    (x : L ⊗[E] H') :
    newtonHom hπ hσπ h' x = newtonHom hπ hσπ h (f.toLinearMap.baseChange L x) := by
  have hf : f.toLinearMap = (f : H' →ₗ[E] H) := LinearMap.ext (BialgHom.toCoalgHom_apply f)
  rw [← newtonHom_comp_map hπ hσπ h f h', BialgHom.comp_apply, BialgHom.coe_tensorProduct_map_id,
    hf]

/-- **Naturality of the Newton morphism in the field**: if `τ : L → L'` intertwines `σ` and `σ'`,
then the Newton morphism of the image `τ(b)` of `b` in `G(L')`, with respect to `π' = τ(π)`, is
obtained from `ν_b` by applying `τ` to the coefficients. For `τ = σ` this says that
`ν_{σ(b)} = σ(ν_b)`. -/
theorem newtonHom_mapValue_rTensor {L' : Type*} [Field L'] [Algebra E L'] {σ' : L' →ₐ[E] L'}
    {π' : L'} (τ : L →ₐ[E] L') (hτ : σ'.comp τ = τ.comp σ) (hτπ : τ π = π') (hπ' : π' ≠ 0)
    (hσ'π' : σ' π' = π')
    (h' : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H σ' (AlgHom.mapValue τ b)).slopeSpace π'))
    (x : L ⊗[E] H) :
    newtonHom hπ' hσ'π' h' (τ.toLinearMap.rTensor H x) =
      MonoidAlgebra.mapRingHom _ (τ : L →+* L') (newtonHom hπ hσπ h x) := by
  let f := (LinearMap.id : H →ₗ[E] H).baseChangeₛₗ (τ := (τ : L →+* L')) τ.commutes
  have hf (y : L ⊗[E] H) : f y = τ.toLinearMap.rTensor H y :=
    congrFun (LinearMap.coe_baseChangeₛₗ_id τ) y
  have hx : x ∈ ⨆ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q :=
    h.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mem q x hx =>
    -- `τ ⊗ id` maps functions of slope `q` for `b` to functions of slope `q` for `τ(b)`.
    have hx' := LinearMap.map_mem_slopeSpaceₛₗ f
      (Ψ := Comodule.semilinearEndOfPoint H σ' (AlgHom.mapValue τ b))
      (fun y ↦ by rw [hf, hf, Comodule.rTensor_semilinearEndOfPoint τ hτ]) hx
    rw [hf, RingHom.coe_coe, hτπ] at hx'
    refine (newtonHom_apply_of_mem hπ' hσ'π' h' hx').trans ?_
    rw [newtonHom_apply_of_mem hπ hσπ h hx, MonoidAlgebra.mapRingHom_single,
      LinearMap.counit_rTensor, AlgHom.toLinearMap_apply, RingHom.coe_coe]

/-- **Descent of the Newton morphism**: if every element of `L` fixed by `σ` lies in `E`, then `ν_b`
is the base change of a homomorphism `ν : D → G` over `E` exactly when `ν_{σ(b)} = ν_b`. Such a `ν`
is unique by `BialgHom.monoidAlgebraBaseChange_injective`. -/
theorem exists_monoidAlgebraBaseChange_eq_newtonHom_iff
    (hσ : ∀ a, σ a = a → a ∈ Set.range (algebraMap E L))
    (h' : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H σ (AlgHom.mapValue σ b)).slopeSpace π)) :
    (∃ ν : H →ₐc[E] CoordinateRing E, ν.monoidAlgebraBaseChange L = newtonHom hπ hσπ h) ↔
      newtonHom hπ hσπ h' = newtonHom hπ hσπ h := by
  have key (x : H) := newtonHom_mapValue_rTensor hπ hσπ h σ rfl hσπ hπ hσπ h' (1 ⊗ₜ x)
  simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at key
  constructor
  · rintro ⟨ν, hν⟩
    refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_)
    ext x q
    have hx := congr(($(key x)).coeff q)
    rw [← hν] at hx ⊢
    simpa [Algebra.ofId_apply] using hx
  · intro heq
    rw [BialgHom.exists_monoidAlgebraBaseChange_eq_iff (algebraMap E L).injective]
    refine fun x q ↦ hσ _ ?_
    rw [← RingHom.coe_coe σ, ← MonoidAlgebra.coeff_mapRingHom, ← key, heq]

/-- The Newton morphism of the unit point is the trivial homomorphism. -/
@[simp]
theorem newtonHom_one
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H σ (1 : WithConv (H →ₐ[E] L))).slopeSpace π)) :
    newtonHom hπ hσπ h =
      (Bialgebra.unitBialgHom L (CoordinateRing L)).comp
        (Bialgebra.counitBialgHom L (L ⊗[E] H)) := by
  rw [newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top, eq_top_iff,
    ← Submodule.baseChange_top, Submodule.baseChange_le_iff_le_comap]
  exact fun x _ ↦ LinearMap.mem_slopeSpace_zero_of_apply_eq (by simp)

/-- **The Newton morphism on characters**: if `x` is a character of `G`, that is, a group-like
element of `H`, whose value at `b` is `π ^ m` up to a `σ`-conjugation, `σ(u) x(b) u⁻¹ = π ^ m` with
`u ≠ 0`, then its composite with `ν_b` is the character of `D` of slope `m`. For `G = 𝔾ₘ` and
`u = 1` this computes the Newton morphism of `π ^ m`. -/
theorem newtonHom_one_tmul_of_isGroupLikeElem {x : H} (hx : IsGroupLikeElem E x) {m : ℤ}
    {u : L} (hu : u ≠ 0) (hm : σ u * b.ofConv x = π ^ m * u) :
    newtonHom hπ hσπ h (1 ⊗ₜ x) = MonoidAlgebra.single (ofAdd (m : ℚ)) 1 := by
  have hmem : (1 ⊗ₜ x : L ⊗[E] H) ∈ (Comodule.semilinearEndOfPoint H σ b).slopeSpace π m := by
    refine (Submodule.smul_mem_iff _ hu).1 (LinearMap.mem_slopeSpace_intCast_of_apply_eq ?_)
    simp [Comodule.endOfPoint_tmul, hx.comul_eq_tmul_self, hm, TensorProduct.smul_tmul']
  simp [newtonHom_apply_of_mem hπ hσπ h hmem, hx.counit_eq_one]

variable (V) in
/-- If `l = r ν_b`, the vectors of weight `m` for `l` are the sums of vectors of slopes `q` with
`q r = m`. -/
theorem cocharacterWeightSpace_eq_iSup_slopeSpace {r : ℚ} {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
    (hl : (character L 1).comp l = (scale L r).comp (newtonHom hπ hσπ h)) (m : ℤ) :
    l.cocharacterWeightSpace (L ⊗[E] V) m =
      ⨆ (q : ℚ) (_ : q * r = m), (Comodule.semilinearEndOfPoint V σ b).slopeSpace π q := by
  rw [cocharacterWeightSpace_eq_iSup_weightSpace _ hl]
  simp only [weightSpace_newtonHom]

variable (V) in
/-- If `l = r ν_b`, the vectors of slope `q` have weight `⌊q r⌋` for `l`: if there is one which is
not `0`, then `q r` is an integer. -/
theorem slopeSpace_le_cocharacterWeightSpace_floor {r : ℚ}
    {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
    (hl : (character L 1).comp l = (scale L r).comp (newtonHom hπ hσπ h)) (q : ℚ) :
    (Comodule.semilinearEndOfPoint V σ b).slopeSpace π q ≤
      l.cocharacterWeightSpace (L ⊗[E] V) ⌊q * r⌋ := by
  rw [cocharacterWeightSpace_eq_iSup_slopeSpace V hπ hσπ h hl]
  by_cases hq : (Comodule.semilinearEndOfPoint V σ b).slopeSpace π q = ⊥
  · exact hq ▸ bot_le
  · rw [← weightSpace_newtonHom V hπ hσπ h] at hq
    obtain ⟨m, hm⟩ := exists_intCast_eq_mul_of_weightSpace_ne_bot _ hl hq
    exact le_iSup₂_of_le q (by rw [← hm, Int.floor_intCast]) le_rfl

end Bialgebra

section HopfAlgebra

variable {H : Type*} [CommSemiring H] [HopfAlgebra E H] {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)}
  {π : L} (hπ : π ≠ 0) (hσπ : σ π = π)
  (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π))

/-- **The Newton morphism of a `σ`-conjugate**: `ν_{g b σ(g)⁻¹} = g ν_b g⁻¹`. In coordinates,
conjugation by `g ∈ G(L)` is the automorphism `TauCeti.HopfAlgebra.pointConjugationBialgEquiv` of
`L ⊗[E] H`. -/
theorem newtonHom_mul_mul_mapValue_inv (g : WithConv (H →ₐ[E] L))
    (h' : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ
      (g * b * (AlgHom.mapValue σ g)⁻¹)).slopeSpace π)) :
    newtonHom hπ hσπ h' = (newtonHom hπ hσπ h).comp
      (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := L) g)).toBialgHom := by
  let ĝ := AlgHom.baseChangePointsMulEquiv (K := L) g
  refine BialgHom.coe_toAlgHom_injective (toConv_injective ?_)
  have hconj := HopfAlgebra.comp_pointConjugationAlgHom ĝ
    (toConv (newtonHom hπ hσπ h : L ⊗[E] H →ₐ[L] CoordinateRing L))
  rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom] at hconj
  refine Eq.trans ?_ hconj.symm
  rw [eq_mul_inv_iff_mul_eq, ← HopfAlgebra.comp_rightTranslationAlgHom]
  have hval {q : ℚ} (x) (hx : x ∈ (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q) :
      (AlgHom.mapValue (Algebra.ofId L (CoordinateRing L)) ĝ *
        toConv (newtonHom hπ hσπ h : L ⊗[E] H →ₐ[L] CoordinateRing L)).ofConv x =
        MonoidAlgebra.single (ofAdd q) (ĝ.ofConv x) := by
    simpa [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.single_mul_single] using
      mul_mapValue_newtonHom_apply hπ hσπ h
        (AlgHom.mapValue (Algebra.ofId L (CoordinateRing L)) ĝ) (AlgHom.id L _) hx
  refine congrArg toConv (Submodule.hom_ext_of_iSup_eq_top h.submodule_iSup_eq_top fun q x hx ↦
    Eq.trans ?_ (hval x hx).symm)
  -- The right translate of `x` by `g` has slope `q` for the conjugate of `b`.
  have hx' := newtonHom_apply_of_mem hπ hσπ h' (LinearMap.map_mem_slopeSpace _
    (Comodule.endOfPoint_semilinearEndOfPoint σ g b) hx)
  rw [← HopfAlgebra.rightTranslationAlgHom_baseChangePointsMulEquiv] at hx'
  refine hx'.trans (congrArg _ ?_)
  simpa only [one_mul, AlgHom.convOne_apply, Algebra.algebraMap_self_apply] using
    HopfAlgebra.ofConv_rightTranslationAlgHom 1 ĝ x

/-- **The `σ`-centralizer of `b` centralizes the Newton morphism**: if `g b σ(g)⁻¹ = b`, then
`g ν_b g⁻¹ = ν_b`. -/
theorem newtonHom_comp_pointConjugationBialgEquiv_of_mul_mul_mapValue_inv_eq
    {g : WithConv (H →ₐ[E] L)}
    (hg : g * b * (AlgHom.mapValue σ g)⁻¹ = b) :
    (newtonHom hπ hσπ h).comp
      (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := L) g)).toBialgHom = newtonHom hπ hσπ h := by
  have h' := h
  rw [← hg] at h'
  rw [← newtonHom_mul_mul_mapValue_inv hπ hσπ h g h', newtonHom_congr hπ hσπ h hg]

/-- **The Newton morphism of the Frobenius twist**: `ν_{σ(b)} = b⁻¹ ν_b b`, since `σ(b)` is the
`σ`-conjugate of `b` by `b⁻¹`. -/
theorem newtonHom_mapValue_eq_comp_pointConjugationBialgEquiv_inv
    (h' : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H σ (AlgHom.mapValue σ b)).slopeSpace π)) :
    newtonHom hπ hσπ h' = (newtonHom hπ hσπ h).comp
      (HopfAlgebra.pointConjugationBialgEquiv
        (AlgHom.baseChangePointsMulEquiv (K := L) b⁻¹)).toBialgHom := by
  have hb : AlgHom.mapValue σ b = b⁻¹ * b * (AlgHom.mapValue σ b⁻¹)⁻¹ := by
    rw [inv_mul_cancel, one_mul, map_inv, inv_inv]
  have h'' := h'
  rw [hb] at h''
  rw [← newtonHom_mul_mul_mapValue_inv hπ hσπ h b⁻¹ h'', newtonHom_congr hπ hσπ h'' hb]

end HopfAlgebra

end TauCeti.SlopeProtorus
