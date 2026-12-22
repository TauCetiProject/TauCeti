/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.Geometry.Hodge.Dual.Rational
public import TauCeti.Geometry.Hodge.Morphism
public import TauCeti.Geometry.Hodge.MumfordTate.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The Mumford–Tate group through complex points

The complex points of the Deligne torus `S` are Zariski dense: a function on `S` vanishing at every
complex point is zero. So a closed `ℚ`-subgroup of `GL(V)` contains the Mumford–Tate group `MT(V)`
of a rational Hodge structure `V` exactly when it contains `h_ℂ(g)` for every `g ∈ S(ℂ)`. This form
of the minimality of `MT(V)` serves to compare Mumford–Tate groups of different Hodge structures, or
in different bases, because `h_ℂ(g)` is an explicit linear map,
`TauCeti.Hodge.HodgeStructureOn.complexDeligneAction`.

## Main declarations

* `TauCeti.DeligneTorus.eq_zero_of_forall_complexPoint_eq_zero`: density of the complex points.
* `TauCeti.Hodge.HodgeStructureOn.complexDelignePoint`: the complex point `h_ℂ(g)` of `GL_V`.
* `TauCeti.Hodge.HodgeStructureOn.le_mumfordTateHopfIdeal_iff_forall_complexDelignePoint`: the
  minimality of `MT(V)` in terms of the points `h_ℂ(g)`.
* `TauCeti.Hodge.HodgeStructureOn.mumfordTateHopfIdeal_eq_conjugate`: isomorphic rational Hodge
  structures have conjugate Mumford–Tate groups in rational bases. For the identity this is the
  change of basis formula.
* `TauCeti.Hodge.HodgeStructureOn.centralizerHopfIdeal_le_mumfordTateHopfIdeal`: rational Hodge
  endomorphisms commute with the Mumford–Tate group.
* `TauCeti.Hodge.HodgeStructureOn.mumfordTateHopfIdeal_dual`: the Mumford–Tate group of the dual is
  the image of that of `V` under inverse transpose.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, pp. 26–27, and the aside after
  Definition 2.16, p. 31.
-/

public section

open CategoryTheory WithConv TauCeti.DeligneTorus TauCeti.GeneralLinear
open scoped TensorProduct Matrix

namespace TauCeti

namespace DeligneTorus

/-! ### Density of the complex points -/

/-- **The complex points of the Deligne torus are dense**: an element of `O(S)` vanishing at every
complex point is zero. -/
theorem eq_zero_of_forall_complexPoint_eq_zero {x : S}
    (h : ∀ g : WithConv (S →ₐ[ℝ] ℂ), g.ofConv x = 0) : x = 0 := by
  set f := splittingBialgEquiv ((1 : ℂ) ⊗ₜ[ℝ] x) with hf
  -- the characters of `S(ℂ)` are linearly independent, and `f` gives the combination of them
  -- whose value at `g` is `g x`
  have hind : LinearIndependent ℂ fun pq : Multiplicative (ℤ × ℤ) ↦
      (fun g : WithConv (S →ₐ[ℝ] ℂ) ↦ (characterGroup ℂ pq g : ℂ)) := by
    refine (linearIndependent_monoidHom (WithConv (S →ₐ[ℝ] ℂ)) ℂ).comp
      (fun pq ↦ (Units.coeHom ℂ).comp (characterGroup ℂ pq)) fun pq pq' heq ↦ ?_
    exact characterGroup_injective (MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun heq g))
  have hval (f : MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ))) (g : WithConv (S →ₐ[ℝ] ℂ)) :
      Finsupp.linearCombination ℂ (fun pq : Multiplicative (ℤ × ℤ) ↦
        (fun g : WithConv (S →ₐ[ℝ] ℂ) ↦ (characterGroup ℂ pq g : ℂ))) f.coeff g =
      AlgHom.liftEquiv ℝ ℂ S ℂ g.ofConv (splittingBialgEquiv.symm f) := by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [MonoidAlgebra.coeff_add, map_add, Pi.add_apply, hf, hf']
    | single pq c =>
      rw [← mul_one c, ← MonoidAlgebra.smul_single', map_smul, map_smul,
        liftEquiv_splittingBialgEquiv_symm_single]
      simp
  have hf0 : f = 0 := by
    rw [← MonoidAlgebra.coeff_eq_zero]
    refine (linearIndependent_iff.mp hind) _ (funext fun g ↦ ?_)
    rw [hval, hf, BialgEquiv.symm_apply_apply]
    simpa using h g
  refine Algebra.TensorProduct.includeRight_injective (R := ℝ) (A := ℂ) (B := S)
    (algebraMap ℝ ℂ).injective (splittingBialgEquiv.injective ?_)
  simpa [← hf] using hf0

/-- Two elements of `O(S)` with the same value at every complex point are equal. -/
theorem ext_complexPoint {x y : S} (h : ∀ g : WithConv (S →ₐ[ℝ] ℂ), g.ofConv x = g.ofConv y) :
    x = y :=
  sub_eq_zero.mp (eq_zero_of_forall_complexPoint_eq_zero fun g ↦ by rw [map_sub, h, sub_self])

/-- Two homomorphisms `S → G_ℝ`, for an affine group `G` over `ℚ`, are equal when every rational
coordinate function on `G` has the same value along both at every complex point of `S`. -/
theorem hom_ext_complexPoint {H : _root_.CommHopfAlgCat.{0} ℚ}
    {h h' : CommHopfAlgCat.baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S}
    (hh : ∀ (g : WithConv (S →ₐ[ℝ] ℂ)) (x : H),
      g.ofConv (h.hom ((1 : ℝ) ⊗ₜ[ℚ] x)) = g.ofConv (h'.hom ((1 : ℝ) ⊗ₜ[ℚ] x))) :
    h = h' := by
  refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun y ↦ ?_)
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  | tmul r x =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul,
      ext_complexPoint fun g ↦ hh g x]

/-- Algebra maps out of `O(GL_d)` with the same value on the generic matrix are equal. -/
private theorem algHom_ext_of_map_genericMatrix {A : Type*} [CommRing A] [Algebra ℚ A] {d : ℕ}
    {φ ψ : coordinateHopfAlgebra ℚ d →ₐ[ℚ] A}
    (h : (genericMatrix ℚ d).map φ = (genericMatrix ℚ d).map ψ) : φ = ψ :=
  coordinateHopfAlgebra_algHom_ext ℚ d fun i j ↦ by
    simpa [genericMatrix_apply] using congrFun₂ h i j

/-- Two homomorphisms `S → GL_{d,ℝ}` are equal when they have the same matrix at every complex point
of `S`. -/
theorem hom_ext_complexPoint_of_genericMatrix {d : ℕ}
    {h h' : CommHopfAlgCat.baseChange (K := ℝ) (coordinateHopfAlgebra ℚ d) ⟶
      _root_.CommHopfAlgCat.of ℝ S}
    (hh : ∀ (g : WithConv (S →ₐ[ℝ] ℂ)) (i j : Fin d),
      g.ofConv (rationalCoordinateMap h (genericMatrix ℚ d i j)) =
        g.ofConv (rationalCoordinateMap h' (genericMatrix ℚ d i j))) :
    h = h' := by
  refine hom_ext_complexPoint fun g x ↦ ?_
  have key : ((g.ofConv : S →+* ℂ).comp (rationalCoordinateMap h)).toRatAlgHom =
      ((g.ofConv : S →+* ℂ).comp (rationalCoordinateMap h')).toRatAlgHom :=
    algHom_ext_of_map_genericMatrix (Matrix.ext fun i j ↦ hh g i j)
  rw [← rationalCoordinateMap_apply, ← rationalCoordinateMap_apply]
  exact DFunLike.congr_fun key x

end DeligneTorus


namespace Hodge

/-! ### Bases of the complexification induced by rational bases -/

section RationalBasis

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {d : ℕ}
variable (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} (b : Module.Basis (Fin d) ℚ Vℚ)

/-- The matrix of the complexification of a rational linear map, in the bases induced by rational
bases, is the image of its rational matrix. -/
theorem toMatrix_rationalMapToComplex {V'ℤ V'ℚ V'ℂ : Type*} [AddCommGroup V'ℤ]
    [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ] {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ}
    {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ} {d' : ℕ} (h'ℚ : IsBaseChange ℚ ι'ℚ) {h'ℂ : IsBaseChange ℂ ι'ℂ}
    (b' : Module.Basis (Fin d') ℚ V'ℚ) (f : Vℚ →ₗ[ℚ] V'ℚ) :
    LinearMap.toMatrix (rationalBasis hℚ hℂ b) (rationalBasis h'ℚ h'ℂ b')
        (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f) =
      (LinearMap.toMatrix b b' f).map (algebraMap ℚ ℂ) := by
  ext i j
  have h : f (b j) = ∑ k, LinearMap.toMatrix b b' f k j • b' k := by
    simp only [LinearMap.toMatrix_apply, b'.sum_repr]
  have h2 : rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f (rationalBasis hℚ hℂ b j) =
      ∑ k, (algebraMap ℚ ℂ (LinearMap.toMatrix b b' f k j)) • rationalBasis h'ℚ h'ℂ b' k := by
    simp only [rationalBasis_apply, rationalMapToComplex_rationalToComplexMap,
      ← rationalToComplexLinearEquiv_one_tmul h'ℚ h'ℂ]
    rw [h, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ, map_smul]
  rw [LinearMap.toMatrix_apply, h2, Module.Basis.repr_sum_self, Matrix.map_apply]

end RationalBasis

end Hodge

namespace Hodge.HodgeStructureOn

/-! ### Morphisms and the action of the Deligne torus -/

/-- A morphism of pure Hodge structures commutes with the action `h_ℂ` of the Deligne torus. -/
theorem IsMorphism.map_complexDeligneAction {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {n : ℤ}
    {hs₁ : HodgeStructureOn W₁ ω₁ n} {hs₂ : HodgeStructureOn W₂ ω₂ n} {f : W₁ →ₗ[ℂ] W₂}
    (hf : IsMorphism hs₁ hs₂ f) (g : WithConv (S →ₐ[ℝ] ℂ)) (x : W₁) :
    f (hs₁.complexDeligneAction g x) = hs₂.complexDeligneAction g (f x) := by
  suffices h : f ∘ₗ hs₁.complexDeligneAction g = hs₂.complexDeligneAction g ∘ₗ f from
    LinearMap.congr_fun h x
  refine hs₁.addHom_ext_of_piece fun p x hx ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hs₁.complexDeligneAction_apply_of_mem g hx,
    hs₂.complexDeligneAction_apply_of_mem g (hf.map_piece_le p ⟨x, hx, rfl⟩), map_smul]

/-! ### The Mumford–Tate group through complex points -/

section Rational

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {n : ℤ} {d : ℕ}
variable (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} (b : Module.Basis (Fin d) ℚ Vℚ)
variable (hs : HodgeStructureOn Vℂ (latticeConjugation hℂ) n)

/-- **The complex point `h_ℂ(g)` of `GL_V`**, for a complex point `g` of the Deligne torus and a
rational Hodge structure `V` with rational basis `b`, as an algebra map from the rational
coordinate ring of `GL_d = GL_V`. Its matrix is that of
`TauCeti.Hodge.HodgeStructureOn.complexDeligneAction`
(`TauCeti.Hodge.HodgeStructureOn.map_genericMatrix_complexDelignePoint`). -/
noncomputable def complexDelignePoint (g : WithConv (S →ₐ[ℝ] ℂ)) :
    coordinateHopfAlgebra ℚ d →ₐ[ℚ] ℂ :=
  ((g.ofConv : S →+* ℂ).comp (rationalCoordinateMap (hs.deligneHom hℚ b))).toRatAlgHom

/-- The point `h_ℂ(g)` evaluates a rational coordinate function `x` at `g` through `h_V`. -/
theorem complexDelignePoint_apply (g : WithConv (S →ₐ[ℝ] ℂ)) (x : coordinateHopfAlgebra ℚ d) :
    hs.complexDelignePoint hℚ b g x = g.ofConv ((hs.deligneHom hℚ b).hom ((1 : ℝ) ⊗ₜ[ℚ] x)) := by
  simp [complexDelignePoint]

/-- The matrix of the point `h_ℂ(g)` of `GL_V` is the matrix of the action of `g` on `V_ℂ` in the
induced basis. -/
@[simp]
theorem map_genericMatrix_complexDelignePoint (g : WithConv (S →ₐ[ℝ] ℂ)) :
    (genericMatrix ℚ d).map (hs.complexDelignePoint hℚ b g) =
      LinearMap.toMatrix (rationalBasis hℚ hℂ b) (rationalBasis hℚ hℂ b)
        (hs.complexDeligneAction g) := by
  ext i j
  rw [Matrix.map_apply, complexDelignePoint_apply, genericMatrix_apply, deligneHom_one_tmul_X,
    ← genericMatrix_apply, realCoordinateBialgHom_genericMatrix]

/-- **The Mumford–Tate group through complex points.** The closed `ℚ`-subgroup of `GL_V` cut out
by a Hopf ideal `I` contains `MT(V)` exactly when it contains `h_ℂ(g)` for every complex point `g`
of the Deligne torus. -/
theorem le_mumfordTateHopfIdeal_iff_forall_complexDelignePoint
    {I : HopfIdeal ℚ (coordinateHopfAlgebra ℚ d)} :
    I ≤ hs.mumfordTateHopfIdeal hℚ b ↔ ∀ g : WithConv (S →ₐ[ℝ] ℂ),
      I.toIdeal ≤
        RingHom.ker (hs.complexDelignePoint hℚ b g : coordinateHopfAlgebra ℚ d →+* ℂ) := by
  rw [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom,
    le_mumfordTateHopfIdeal_iff_toIdeal_le_rationalCoordinateKernel]
  refine ⟨fun h g x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [RingHom.mem_ker, RingHom.coe_coe, complexDelignePoint_apply,
      mem_rationalCoordinateKernel.mp (h hx), map_zero]
  · refine mem_rationalCoordinateKernel.mpr (eq_zero_of_forall_complexPoint_eq_zero fun g ↦ ?_)
    rw [← complexDelignePoint_apply]
    exact h g hx

/-! ### Transport of Mumford–Tate groups -/

section Transport

variable {V'ℤ V'ℚ V'ℂ : Type*} [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ]
  [AddCommGroup V'ℂ] [Module ℂ V'ℂ] {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ} {n' : ℤ}
variable (h'ℚ : IsBaseChange ℚ ι'ℚ) {h'ℂ : IsBaseChange ℂ ι'ℂ} (b' : Module.Basis (Fin d) ℚ V'ℚ)
variable {hs}

/-- If the complex points of `h_{V'}` are those of `h_V` followed by an automorphism of `GL_d`
over `ℚ` with coordinate automorphism `e`, then the Mumford–Tate ideal of `V'` is the inverse image
of that of `V` under `e`. -/
theorem mumfordTateHopfIdeal_eq_comapOfSurjective
    {hs' : HodgeStructureOn V'ℂ (latticeConjugation h'ℂ) n'}
    (e : coordinateHopfAlgebra ℚ d ≅ coordinateHopfAlgebra ℚ d)
    (h : ∀ g : WithConv (S →ₐ[ℝ] ℂ), hs'.complexDelignePoint h'ℚ b' g =
      (hs.complexDelignePoint hℚ b g).comp
        (e.hom.hom : coordinateHopfAlgebra ℚ d →ₐ[ℚ] coordinateHopfAlgebra ℚ d)) :
    hs'.mumfordTateHopfIdeal h'ℚ b' =
      (hs.mumfordTateHopfIdeal hℚ b).comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  rw [mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom,
    mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom,
    DeligneTorus.comapOfSurjective_mumfordTateHopfIdeal]
  congr 1
  refine hom_ext_complexPoint fun g x ↦ ?_
  rw [← complexDelignePoint_apply, h, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    CommHopfAlgCat.baseChangeMap_apply_tmul, ← complexDelignePoint_apply]
  rfl

/-- **Mumford–Tate groups of isomorphic rational Hodge structures.** Let `f : V ≃ V'` be a rational
isomorphism whose complexification is a morphism of Hodge structures, with matrix `P` in rational
bases of `V` and `V'`. Then `MT(V')` is `P MT(V) P⁻¹`. For `f` the identity this is the change of
basis formula. -/
theorem mumfordTateHopfIdeal_eq_conjugate
    {hs' : HodgeStructureOn V'ℂ (latticeConjugation h'ℂ) n} (f : Vℚ ≃ₗ[ℚ] V'ℚ)
    (hf : IsMorphism hs hs' (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f.toLinearMap))
    (P : Matrix.GeneralLinearGroup (Fin d) ℚ) (hP : P.val = LinearMap.toMatrix b b' f) :
    hs'.mumfordTateHopfIdeal h'ℚ b' =
      (hs.mumfordTateHopfIdeal hℚ b).conjugate ((pointsMulEquiv (R := ℚ) (A := ℚ) d).symm P) := by
  rw [← comapOfSurjective_conjCoordinateIso_eq_conjugate]
  refine mumfordTateHopfIdeal_eq_comapOfSurjective hℚ b h'ℚ b' (conjCoordinateIso P) fun g ↦ ?_
  refine algHom_ext_of_map_genericMatrix ?_
  have hconj := congrArg Units.val (pointsMulEquiv_toConv_comp_conjCoordinateIso P ℂ
    (toConv (hs.complexDelignePoint hℚ b g)))
  rw [pointsMulEquiv_apply, ← map_genericMatrix_eq_coe_pointToGeneralLinear, pointsMulEquiv_apply,
    Units.val_mul, Units.val_mul, ← map_genericMatrix_eq_coe_pointToGeneralLinear, ofConv_toConv,
    map_genericMatrix_complexDelignePoint] at hconj
  rw [hconj, map_genericMatrix_complexDelignePoint, Units.eq_mul_inv_iff_mul_eq]
  have hP' : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℂ) P).val =
      LinearMap.toMatrix (rationalBasis hℚ hℂ b) (rationalBasis h'ℚ h'ℂ b')
        (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f.toLinearMap) := by
    rw [toMatrix_rationalMapToComplex, ← hP]
    rfl
  rw [hP', ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  exact congrArg _ (LinearMap.ext fun x ↦ (hf.map_complexDeligneAction g x).symm)

end Transport

/-! ### Endomorphisms -/

/-- **Rational Hodge endomorphisms commute with the Mumford–Tate group**: the centralizer in
`GL_d` of the matrix of a rational endomorphism of `V` whose complexification is a morphism of
Hodge structures contains `MT(V)`. -/
theorem centralizerHopfIdeal_le_mumfordTateHopfIdeal (f : Vℚ →ₗ[ℚ] Vℚ)
    (hf : IsMorphism hs hs (rationalMapToComplex hℚ hℂ hℚ hℂ f)) :
    centralizerHopfIdeal (coordinateHopfAlgebra ℚ d)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := d)).symm (LinearMap.toMatrix b b f)) ≤
      hs.mumfordTateHopfIdeal hℚ b := by
  refine (hs.le_mumfordTateHopfIdeal_iff_forall_complexDelignePoint hℚ b).mpr fun g ↦ ?_
  rw [centralizerHopfIdeal_le_ker_iff_commute_map_genericMatrix,
    map_genericMatrix_complexDelignePoint, ← toMatrix_rationalMapToComplex hℚ b hℚ b (hℂ := hℂ)
      (h'ℂ := hℂ), Commute, SemiconjBy, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
  exact congrArg _ (LinearMap.ext fun x ↦ hf.map_complexDeligneAction g x)

/-! ### Duals -/

section Dual

variable [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ]

/-- **The Mumford–Tate group of the dual Hodge structure** is the image of the Mumford–Tate group
under inverse transpose, in the dual rational basis. -/
theorem mumfordTateHopfIdeal_dual (hs : HodgeStructure hℂ n) :
    hs.dual.mumfordTateHopfIdeal (isBaseChange_rationalDualLatticeMap hℚ) b.dualBasis =
      (hs.mumfordTateHopfIdeal hℚ b).comapOfSurjective (inverseTransposeCoordinateIso ℚ d).hom.hom
        (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso ℚ d).hom).2 := by
  refine mumfordTateHopfIdeal_eq_comapOfSurjective hℚ b
    (isBaseChange_rationalDualLatticeMap hℚ) b.dualBasis _ fun g ↦ ?_
  refine algHom_ext_of_map_genericMatrix ?_
  have hinv := congrArg Units.val (pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso ℂ
    (toConv (hs.complexDelignePoint hℚ b g)))
  rw [pointsMulEquiv_apply, ← map_genericMatrix_eq_coe_pointToGeneralLinear, ofConv_toConv,
    Matrix.GeneralLinearGroup.coe_inverseTranspose] at hinv
  have hbasis : rationalBasis (isBaseChange_rationalDualLatticeMap hℚ)
      (isBaseChange_dualLatticeMap hℂ) b.dualBasis =
      (rationalBasis hℚ hℂ b).dualBasis :=
    Module.Basis.eq_of_apply_eq fun i ↦ rationalBasis_dualBasis hℚ b i
  have haction : hs.dual.complexDeligneAction g = (hs.complexDeligneAction g⁻¹).dualMap := by
    rw [← HodgeStructureOn.dual_complexDeligneAction]
    refine hs.dual.addHom_ext_of_piece fun p x hx ↦ ?_
    rw [hs.dual.complexDeligneAction_apply_of_mem g hx,
      (HodgeStructureOn.dual hs).complexDeligneAction_apply_of_mem g (by simpa using hx)]
  have hinverse : ((pointToGeneralLinear d (toConv (hs.complexDelignePoint hℚ b g)))⁻¹).val =
      LinearMap.toMatrix (rationalBasis hℚ hℂ b) (rationalBasis hℚ hℂ b)
        (hs.complexDeligneAction g⁻¹) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [← map_genericMatrix_eq_coe_pointToGeneralLinear, map_genericMatrix_complexDelignePoint,
      ← LinearMap.toMatrix_mul, ← map_mul]
    exact congrArg _ ((congrArg _ (mul_inv_cancel g)).trans (map_one _)) |>.trans
      (LinearMap.toMatrix_one _)
  rw [hinv, map_genericMatrix_complexDelignePoint, hbasis, haction,
    pointsMulEquiv_apply, hinverse]
  exact LinearMap.toMatrix_transpose _

end Dual

end Rational

end Hodge.HodgeStructureOn

end TauCeti
