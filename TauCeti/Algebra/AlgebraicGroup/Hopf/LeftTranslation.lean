/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Cofree
public import TauCeti.Algebra.HopfAlgebra.Integral
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Left translations of an affine group

Left translation by a base-valued point is an automorphism of the coordinate algebra.
Its pullback is convolution of the constant point with the universal point, in that order.
This is the source translation that intertwines a representation's orbit map with the
linear action on its target. The formula holds on points over every commutative algebra.
Equivalently, left translation applies the point to the first tensor factor of the
comultiplication, and it fixes a point valued in an algebra with injective structure map only
when the translating point is the identity. Over a field this makes the translation by a
rational point `g ≠ 1` free: the differences `leftTranslationAlgEquiv g a - a` generate the unit
ideal (`TauCeti.HopfAlgebra.span_range_leftTranslationAlgEquiv_sub_eq_top`).

A left invariant integral is invariant under these translations
(`LinearMap.IsLeftInvariantIntegral.apply_leftTranslationAlgEquiv`). More generally, its scalar
extension is invariant under translation by a point with values in any commutative algebra
(`LinearMap.IsLeftInvariantIntegral.baseChange_translatedAlgHom`,
`LinearMap.IsLeftInvariantIntegral.baseChange_translate`). For a reduced group of finite
type over a field, this compares the integrals of two functions when the translate of one of them
differs from the other by a constant on geometric points
(`LinearMap.IsLeftInvariantIntegral.apply_eq_add_of_forall_mul_apply_eq`).

Left translations commute with right translations
(`TauCeti.HopfAlgebra.leftTranslationAlgEquiv_rightTranslationAlgHom`).

Right translation and conjugation by the same point are related by
`(ρ_g f)(x (g y g⁻¹)) = f((x g) y)`
(`TauCeti.HopfAlgebra.map_id_pointConjugationAlgHom_comp_comulAlgHom_comp_rightTranslationAlgHom`),
the identity that transports weight functions of a subgroup to those of a conjugate subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§2 and 7.c.
* Formal precursors: `HopfAlgebra.rightTranslationAlgAut` and
  `HopfAlgebra.pointConjugationBialgEquiv`.
-/

public section

open WithConv

namespace TauCeti.HopfAlgebra

section RightTranslation

variable {R H : Type*} [CommSemiring R] [CommSemiring H] [_root_.HopfAlgebra R H]

/-- **Right translation and conjugation by the same point.** For a point `g`, the right translate
`ρ_g f` of a function satisfies `(ρ_g f)(x (g y g⁻¹)) = f((x g) y)`: conjugating the second
variable of the comultiplication of `ρ_g f` gives the right translate, in the first variable, of
the comultiplication of `f`. -/
theorem map_id_pointConjugationAlgHom_comp_comulAlgHom_comp_rightTranslationAlgHom
    (g : WithConv (H →ₐ[R] R)) :
    (Algebra.TensorProduct.map (AlgHom.id R H) (pointConjugationAlgHom g)).comp
        ((_root_.Bialgebra.comulAlgHom R H).comp (rightTranslationAlgHom g)) =
      (Algebra.TensorProduct.map (rightTranslationAlgHom g) (AlgHom.id R H)).comp
        (_root_.Bialgebra.comulAlgHom R H) := by
  apply toConv_injective
  rw [← AlgHom.comp_assoc, comp_rightTranslationAlgHom
      (x := toConv ((Algebra.TensorProduct.map (AlgHom.id R H) (pointConjugationAlgHom g)).comp
        (_root_.Bialgebra.comulAlgHom R H))),
    _root_.AlgHom.toConv_comp_comulAlgHom, _root_.AlgHom.toConv_comp_comulAlgHom]
  simp only [Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
  rw [comp_pointConjugationAlgHom, comp_rightTranslationAlgHom]
  -- Both sides are now `x g y` in the convolution group of `H ⊗[R] H`-valued points.
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- The applied form of
`map_id_pointConjugationAlgHom_comp_comulAlgHom_comp_rightTranslationAlgHom`: conjugating the
second tensor factor of the comultiplication of a right translate `ρ_g f` gives the right
translate, in the first tensor factor, of the comultiplication of `f`. -/
theorem lTensor_pointConjugationAlgHom_comul_rightTranslationAlgHom (g : WithConv (H →ₐ[R] R))
    (f : H) :
    (pointConjugationAlgHom g).toLinearMap.lTensor H
        (Coalgebra.comul (rightTranslationAlgHom g f)) =
      (rightTranslationAlgHom g).toLinearMap.rTensor H (Coalgebra.comul f) := by
  have h := congrArg AlgHom.toLinearMap
    (map_id_pointConjugationAlgHom_comp_comulAlgHom_comp_rightTranslationAlgHom g)
  simp only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, AlgHom.toLinearMap_id, ← LinearMap.lTensor_def,
    ← LinearMap.rTensor_def] at h
  exact LinearMap.congr_fun h f

end RightTranslation

section BaseChange

open scoped TensorProduct

variable {R H S T : Type*} [CommSemiring R] [Semiring H] [_root_.Bialgebra R H]
  [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T] {I : H →ₗ[R] R}

/-- Integrating the function `x ↦ a(g x)` against a left invariant integral, for a point `g` with
values in `S`, gives the integral of `a`. -/
@[simp]
theorem _root_.LinearMap.IsLeftInvariantIntegral.baseChange_translatedAlgHom
    (hI : I.IsLeftInvariantIntegral) (g : H →ₐ[R] S) (a : H) :
    Module.Dual.baseChange S I (g.translatedAlgHom a) = algebraMap R S (I a) := by
  have h := LinearMap.tensorComponent_rTensor I g.toLinearMap (Coalgebra.comul a)
  rw [(LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hI).tensorComponent_comul,
    LinearMap.tensorComponent_eq_restrictScalars_baseChange] at h
  simpa [AlgHom.translatedAlgHom_apply, AlgHom.rTensor_toLinearMap_apply,
    Algebra.algebraMap_eq_smul_one] using h

/-- The scalar extension of a left invariant integral is invariant under translation by a point
`g` with values in `T`, over a map `θ : S → T` of coefficient algebras. -/
@[simp]
theorem _root_.LinearMap.IsLeftInvariantIntegral.baseChange_translate
    (hI : I.IsLeftInvariantIntegral) (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) (x : S ⊗[R] H) :
    Module.Dual.baseChange T I (ComoduleAlgebra.translate θ g x) =
      θ (Module.Dual.baseChange S I x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    have h : θ s ⊗ₜ[R] (1 : H) = algebraMap T (T ⊗[R] H) (θ s) := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [ComoduleAlgebra.translate_tmul, h, ← Algebra.smul_def, map_smul,
      hI.baseChange_translatedAlgHom]
    simp [Algebra.smul_def, mul_comm]

end BaseChange

variable {R H : Type*} [CommSemiring R] [CommSemiring H] [_root_.HopfAlgebra R H]

/-- Pullback by left translation by a base-valued point. -/
noncomputable def leftTranslationAlgEquiv (g : WithConv (H →ₐ[R] R)) : H ≃ₐ[R] H :=
  (pointConjugationBialgEquiv g).toAlgEquiv.trans (rightTranslationAlgAut g)

/-- Left translation is conjugation followed by right translation, on coordinate rings. -/
theorem leftTranslationAlgEquiv_toAlgHom (g : WithConv (H →ₐ[R] R)) :
    (leftTranslationAlgEquiv g).toAlgHom =
      (rightTranslationAlgHom g).comp (pointConjugationAlgHom g) := by
  rw [← pointConjugationBialgEquiv_toAlgHom, ← rightTranslationAlgAut_toAlgHom]
  -- `leftTranslationAlgEquiv g` is by definition the `AlgEquiv.trans` of the two equivalences, and
  -- the algebra map of a `trans` is the composite.
  rfl

/-- A homomorphism of affine groups commutes with left translation by a point and its image. -/
theorem _root_.BialgHom.comp_leftTranslationAlgEquiv {K : Type*} [CommSemiring K]
    [_root_.HopfAlgebra R K] (f : H →ₐc[R] K) (g : WithConv (K →ₐ[R] R)) :
    f.toAlgHom.comp (leftTranslationAlgEquiv (BialgHom.mapDomain f g)).toAlgHom =
      (leftTranslationAlgEquiv g).toAlgHom.comp f.toAlgHom := by
  rw [leftTranslationAlgEquiv_toAlgHom, leftTranslationAlgEquiv_toAlgHom, ← AlgHom.comp_assoc,
    f.comp_rightTranslationAlgHom, AlgHom.comp_assoc, f.comp_pointConjugationAlgHom_mapDomain,
    AlgHom.comp_assoc]

/-- The coordinate map of left translation is convolution of the constant translating
point with the universal point. -/
theorem toConv_leftTranslationAlgEquiv (g : WithConv (H →ₐ[R] R)) :
    toConv (leftTranslationAlgEquiv g).toAlgHom =
      AlgHom.mapValue (Algebra.ofId R H) g * toConv (AlgHom.id R H) := by
  rw [leftTranslationAlgEquiv_toAlgHom, comp_pointConjugationAlgHom, toConv_rightTranslationAlgHom]
  simp [mul_assoc]

/-- Left translation evaluates by applying the point to the first tensor factor of the
comultiplication. -/
theorem leftTranslationAlgEquiv_apply (g : WithConv (H →ₐ[R] R)) (x : H) :
    leftTranslationAlgEquiv g x =
      TensorProduct.lid R H (g.ofConv.toLinearMap.rTensor H (Coalgebra.comul x)) := by
  have h := DFunLike.congr_fun (congrArg ofConv (toConv_leftTranslationAlgEquiv g)) x
  rw [ofConv_toConv, AlgHom.convMul_apply] at h
  refine h.trans ?_
  induction Coalgebra.comul (R := R) x using TensorProduct.inductionOn with
  | tmul a b => simp [Algebra.smul_def]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- A left invariant integral is invariant under left translation by a point. -/
@[simp]
theorem _root_.LinearMap.IsLeftInvariantIntegral.apply_leftTranslationAlgEquiv {I : H →ₗ[R] R}
    (hI : I.IsLeftInvariantIntegral) (g : WithConv (H →ₐ[R] R)) (x : H) :
    I (leftTranslationAlgEquiv g x) = I x := by
  have h := congr($((LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mp hI).convMul
    (toConv g.ofConv.toLinearMap)).ofConv x)
  rw [ConvolutionDual.mul_apply_eq_rTensor] at h
  simpa [leftTranslationAlgEquiv_apply] using h

/-- Left translation scales a group-like element by its value at the translating point. -/
theorem leftTranslationAlgEquiv_of_isGroupLikeElem (g : WithConv (H →ₐ[R] R))
    {x : H} (hx : IsGroupLikeElem R x) :
    leftTranslationAlgEquiv g x = g.ofConv x • x := by
  rw [leftTranslationAlgEquiv_apply, hx.comul_eq_tmul_self]
  simp

/-- Precomposition by left translation multiplies an arbitrary algebra-valued point
on the left by the constant translating point. -/
theorem toConv_comp_leftTranslationAlgEquiv {A : Type*} [CommSemiring A] [Algebra R A]
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    toConv (x.ofConv.comp (leftTranslationAlgEquiv g).toAlgHom) =
      AlgHom.mapValue (Algebra.ofId R A) g * x := by
  have h := congrArg (AlgHom.mapValue x.ofConv) (toConv_leftTranslationAlgEquiv g)
  rw [map_mul, AlgHom.mapValue_mapValue_ofId] at h
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id] using h

/-- **Left translation commutes with right translation.** The comultiplication of a left-translated
function is the left translate, in the first variable, of its comultiplication:
`(λ_g f)(x y) = f((g x) y)`. -/
theorem map_leftTranslationAlgEquiv_id_comp_comulAlgHom (g : WithConv (H →ₐ[R] R)) :
    (Algebra.TensorProduct.map (leftTranslationAlgEquiv g).toAlgHom (AlgHom.id R H)).comp
        (_root_.Bialgebra.comulAlgHom R H) =
      (_root_.Bialgebra.comulAlgHom R H).comp (leftTranslationAlgEquiv g).toAlgHom := by
  apply toConv_injective
  rw [_root_.AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id,
    toConv_comp_leftTranslationAlgEquiv g
      (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[R] TensorProduct R H H)),
    toConv_comp_leftTranslationAlgEquiv g (toConv (_root_.Bialgebra.comulAlgHom R H)),
    Bialgebra.comulPoint_eq_include_mul, mul_assoc]

/-- Left translation by the identity point is the identity algebra automorphism. -/
@[simp]
theorem leftTranslationAlgEquiv_one :
    leftTranslationAlgEquiv (1 : WithConv (H →ₐ[R] R)) = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply toConv_injective
  rw [toConv_leftTranslationAlgEquiv, map_one, one_mul]
  rfl

/-- Pullback by left translation reverses the order of convolution products. -/
@[simp]
theorem leftTranslationAlgEquiv_mul (g h : WithConv (H →ₐ[R] R)) :
    leftTranslationAlgEquiv (g * h) =
      leftTranslationAlgEquiv h * leftTranslationAlgEquiv g := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply toConv_injective
  -- The monoid hom identifies multiplication of equivalences with composition of algebra maps.
  rw [show (leftTranslationAlgEquiv h * leftTranslationAlgEquiv g).toAlgHom =
    (leftTranslationAlgEquiv h).toAlgHom.comp (leftTranslationAlgEquiv g).toAlgHom from
      map_mul (AlgEquiv.toAlgHomHom R H) _ _]
  rw [toConv_comp_leftTranslationAlgEquiv,
    toConv_leftTranslationAlgEquiv, toConv_leftTranslationAlgEquiv, map_mul, mul_assoc]

/-- Left translation by the inverse point is the inverse algebra automorphism. -/
@[simp]
theorem leftTranslationAlgEquiv_inv (g : WithConv (H →ₐ[R] R)) :
    leftTranslationAlgEquiv g⁻¹ = (leftTranslationAlgEquiv g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← leftTranslationAlgEquiv_mul, mul_inv_cancel, leftTranslationAlgEquiv_one]

/-- Left translations commute with right translations. -/
theorem leftTranslationAlgEquiv_rightTranslationAlgHom (g g' : WithConv (H →ₐ[R] R)) (h : H) :
    leftTranslationAlgEquiv g (rightTranslationAlgHom g' h) =
      rightTranslationAlgHom g' (leftTranslationAlgEquiv g h) := by
  refine DFunLike.congr_fun (f := (leftTranslationAlgEquiv g).toAlgHom.comp
    (rightTranslationAlgHom g')) (g := (rightTranslationAlgHom g').comp
      (leftTranslationAlgEquiv g).toAlgHom) (toConv_injective ?_) h
  rw [toConv_comp_leftTranslationAlgEquiv g (toConv (rightTranslationAlgHom g')),
    comp_rightTranslationAlgHom (toConv (leftTranslationAlgEquiv g).toAlgHom),
    toConv_leftTranslationAlgEquiv, toConv_rightTranslationAlgHom, mul_assoc]

/-- Left translation by a base-valued point fixes a point valued in an algebra with injective
structure map only when the translating point is the identity. Thus the left translation action
of the rational points is free on algebra-valued points. -/
theorem comp_leftTranslationAlgEquiv_eq_self_iff {A : Type*} [CommSemiring A] [Algebra R A]
    (hA : Function.Injective (algebraMap R A)) (g : WithConv (H →ₐ[R] R)) (x : H →ₐ[R] A) :
    x.comp (leftTranslationAlgEquiv g).toAlgHom = x ↔ g = 1 := by
  have hmul := toConv_comp_leftTranslationAlgEquiv g (toConv x)
  rw [ofConv_toConv] at hmul
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hmul
    exact AlgHom.mapValue_injective (φ := Algebra.ofId R A) hA
      ((mul_eq_right.mp hmul.symm).trans (map_one _).symm)
  · rw [h, leftTranslationAlgEquiv_one]
    ext a
    simp

/-- Over a field `k`, left translation by a rational point `g ≠ 1` fixes no point valued in a
residue field of `H`: the differences `leftTranslationAlgEquiv g a - a` generate the unit ideal. -/
theorem span_range_leftTranslationAlgEquiv_sub_eq_top {k H : Type*} [Field k] [CommRing H]
    [_root_.HopfAlgebra k H] {g : WithConv (H →ₐ[k] k)} (hg : g ≠ 1) :
    Ideal.span (Set.range fun a : H ↦ leftTranslationAlgEquiv g a - a) = ⊤ := by
  -- Otherwise the differences lie in a maximal ideal `m`, and translation by `g` fixes the
  -- point `H → H ⧸ m`.
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let : Field (H ⧸ m) := Ideal.Quotient.field m
  refine hg ((comp_leftTranslationAlgEquiv_eq_self_iff (algebraMap k (H ⧸ m)).injective g
    (Ideal.Quotient.mkₐ k m)).1 (AlgHom.ext fun a ↦ ?_))
  exact Ideal.Quotient.eq.2 (hle (Ideal.subset_span ⟨a, rfl⟩))

/-- Let `G = Spec C` be a reduced affine group of finite type over a field `k`, and let `K` be an
algebraically closed extension of `k`. If the left translate of the function `a` by the rational
point `r` is `z + b` on `K`-valued points, with `z` constant, then a left invariant integral `I`
satisfies `I a = z * I 1 + I b`. -/
theorem _root_.LinearMap.IsLeftInvariantIntegral.apply_eq_add_of_forall_mul_apply_eq
    {k C K : Type*} [Field k] [CommRing C] [_root_.HopfAlgebra k C] [Algebra.FiniteType k C]
    [IsReduced C] [Field K] [Algebra k K] [IsAlgClosed K] {I : C →ₗ[k] k}
    (hI : I.IsLeftInvariantIntegral) {a b : C} {r : WithConv (C →ₐ[k] k)} {z : k}
    (h : ∀ s : WithConv (C →ₐ[k] K),
      (AlgHom.mapValue (Algebra.ofId k K) r * s).ofConv a = algebraMap k K z + s.ofConv b) :
    I a = z * I 1 + I b := by
  -- Points separate the elements of the reduced algebra `C`.
  have hab : leftTranslationAlgEquiv r a = algebraMap k C z + b := by
    refine eq_of_forall_algHom_apply_eq (k := k) (K := K) fun s ↦ ?_
    have hs := congr(($(toConv_comp_leftTranslationAlgEquiv r (toConv s))).ofConv a)
    rw [h (toConv s)] at hs
    simpa using hs
  rw [← hI.apply_leftTranslationAlgEquiv r a, hab, map_add, Algebra.algebraMap_eq_smul_one,
    map_smul, smul_eq_mul]

end TauCeti.HopfAlgebra
