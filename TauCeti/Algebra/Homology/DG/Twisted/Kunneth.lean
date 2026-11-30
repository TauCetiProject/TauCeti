/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Filtration
public import TauCeti.Algebra.Homology.DG.Twisted.TrivialAction
public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.Algebra.Homology.ModuleCat.Tensor
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.Algebra.Homology.Semisimple

/-!
# Twisted complexes of scalar cocycles and their Künneth theorem

Let `m` be a twisting cocycle on a finite set `P` graded by `ind`, with values in a differential
graded algebra `A` over `R`, and let `(ℳ, dM)` be a differential graded right module over `A`.
Suppose that every entry of `m` acts on the coefficients by a scalar, `α · m x y = c x y • α` for a
matrix `c` over `R`. Then the twisted complex `ℳ ⊗ ⟨P⟩` is the tensor product of two complexes of
`R`-modules (`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`):

`𝒞 ⊗ 𝒦_c ≅ ℳ ⊗ ⟨P⟩`,

where `𝒞` is the underlying cochain complex of `(ℳ, dM)` and `𝒦_c` is the complex of free
`R`-modules on `P` whose differential has the matrix `c`, the generator `x` sitting in degree
`-ind x` (`TauCeti.gradedMatrixComplex`). The isomorphism sends `α ⊗ x` to `α ⊗ x`. It commutes
with the differentials because the Koszul sign `(-1) ^ |α|` of the twisted differential is the
tensor sign of the cochain complexes indexed by `ℤ`.

So over a semisimple ring, for instance a field, the Künneth theorem computes the homology of the
twisted complex (`TauCeti.TwistingCocycle.twistedHomologyKunnethIso`):

`⨁_{p + q = n} Hᵖ(𝒞) ⊗ H^q(𝒦_c) ≅ Hⁿ(ℳ ⊗ ⟨P⟩)`.

The main case is the image `ε ∘ m` of a twisting cocycle under the trivial action of an
augmentation `ε : A → R` (`TauCeti.DGAlgAugmentation.trivialAction`), whose entries
`ε(m x y)` act by scalars on every module. The **augmented matrix**
`TauCeti.TwistingCocycle.augmentedMatrix` of `m` has the entries `ε(m x y)`. They vanish outside
index difference one, and the matrix squares to zero, by the twisting equation and since `ε`
annihilates differentials. Its complex `𝒦_{ε ∘ m}`
(`TauCeti.TwistingCocycle.augmentedCochainComplex`) is the classical complex of `m`: for the
Barraud–Cornea cocycle of a Morse function it is the complex of augmented counts of trajectories.
With coefficients acted on trivially through `ε`, such as the chains on the fibre of a trivial
fibration, the twisted complex of `m` is that of `ε ∘ m`
(`TauCeti.TwistingCocycle.twistedCochainComplexTrivialActionIso`), hence the tensor product of
the coefficients with the classical complex (`TauCeti.TwistingCocycle.mapTrivialActionTensorIso`).

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`: the twisted complex of a cocycle acting
  by scalars is the tensor product of the coefficients with the complex of the graded matrix.
* `TauCeti.TwistingCocycle.twistedHomologyKunnethIso`: its Künneth isomorphism over a semisimple
  ring.
* `TauCeti.TwistingCocycle.augmentedMatrix`, `TauCeti.TwistingCocycle.augmentedCochainComplex`:
  the matrix `ε(m x y)` of an augmented cocycle and its complex.
* `TauCeti.TwistingCocycle.mapTrivialActionTensorIso`: the twisted complex of `ε ∘ m` is the tensor
  product of the coefficients with the augmented complex, and
  `TauCeti.TwistingCocycle.mapTrivialActionHomologyKunnethIso` is its Künneth isomorphism.

## Main results

* `TauCeti.TwistingCocycle.augmentedMatrix_mul_self`: the augmented matrix squares to zero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7, the DG Morse complex of
  a trivial fibration.
* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MulOpposite HomologicalComplex
open scoped TensorProduct

namespace TauCeti

universe u uA

/-! ### Homogeneous families of the twisted grading -/

section Grading

variable {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

/-- The family `x ↦ g x • α`, for `α` of degree `p` and `g` of degree `q` for the grading in which
the generator `x` has degree `-ind x`, has total degree `p + q` in the twisted complex. -/
private theorem smul_mem_twistedTotalGrading {M : Type*} [AddCommGroup M] [Module R M]
    {ℳ : ℤ → Submodule R M} {p q n : ℤ} (hpq : p + q = n) {α : M} (hα : α ∈ ℳ p)
    {g : P → R} (hg : g ∈ twistedTotalGrading (trivialGrading R R) ind q) :
    (fun x ↦ g x • α) ∈ twistedTotalGrading ℳ ind n := by
  refine mem_twistedTotalGrading_iff.2 fun x ↦ ?_
  rcases (mem_trivialGrading_iff R R).1 (mem_twistedTotalGrading_iff.1 hg x) with hx | hx
  · rw [show n + ind x = p by omega]
    exact Submodule.smul_mem _ _ hα
  · rw [hx, zero_smul]
    exact zero_mem _

variable [DecidableEq P]

/-- The generator `x` lies in degree `-ind x`. -/
private theorem single_mem_twistedTotalGrading {x : P} {q : ℤ} (hx : -ind x = q) :
    (Pi.single x 1 : P → R) ∈ twistedTotalGrading (trivialGrading R R) ind q := by
  refine mem_twistedTotalGrading_iff.2 fun y ↦ (mem_trivialGrading_iff R R).2 ?_
  rcases eq_or_ne y x with rfl | hy
  · exact Or.inl (by omega)
  · exact Or.inr (Pi.single_eq_of_ne hy 1)

/-- The coordinate `g x` of an element `g` of degree `q`, times the generator `x`, again lies in
degree `q`. -/
private theorem smul_single_mem_twistedTotalGrading {q : ℤ} {g : P → R}
    (hg : g ∈ twistedTotalGrading (trivialGrading R R) ind q) (x : P) :
    g x • (Pi.single x 1 : P → R) ∈ twistedTotalGrading (trivialGrading R R) ind q := by
  rcases (mem_trivialGrading_iff R R).1 (mem_twistedTotalGrading_iff.1 hg x) with hx | hx
  · exact Submodule.smul_mem _ _ (single_mem_twistedTotalGrading (by omega))
  · rw [hx, zero_smul]
    exact zero_mem _

end Grading

/-! ### The terms of the complex of a graded matrix as families on `P` -/

section MatrixComplex

variable {R : Type u} [CommRing R] {P : Type u} [Fintype P] {ind : P → ℤ}
  (c : Matrix P P R) (hc : ∀ x y, c x y ≠ 0 → -ind y = -ind x + 1) (hcc : c * c = 0)

/-- The complex of the graded matrix `c`, the generator `x` sitting in degree `-ind x`. -/
local notation "𝒦" => gradedMatrixComplex (fun x ↦ -ind x) c hc hcc

/-- Its basis of generators in degree `q`. -/
local notation "bK" => gradedMatrixComplexBasis (fun x ↦ -ind x) c hc hcc

omit [Fintype P] in
/-- The families on `P` of degree `q` are the families on the generators of degree `q`. -/
private def supportedEquiv (q : ℤ) :
    ({x // -ind x = q} → R) ≃ₗ[R] twistedTotalGrading (trivialGrading R R) ind q :=
  LinearEquiv.ofLinearMap
    (LinearMap.codRestrict _ (indexExtend R R (fun x ↦ -ind x) q) fun g ↦
      mem_twistedTotalGrading_iff.2 fun x ↦ (mem_trivialGrading_iff R R).2 <| by
        by_cases hx : -ind x = q
        · exact Or.inl (by omega)
        · exact Or.inr (indexExtend_apply_of_ne (ind := fun x ↦ -ind x) g hx))
    (LinearMap.funLeft R R (Subtype.val : {x // -ind x = q} → P) ∘ₗ Submodule.subtype _)
    (LinearMap.ext fun g ↦ Subtype.ext <| funext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.id_apply]
      by_cases hx : -ind x = q
      · exact indexExtend_apply_of_eq (ind := fun x ↦ -ind x) _ hx
      · rw [indexExtend_apply_of_ne (ind := fun x ↦ -ind x) _ hx]
        rcases (mem_trivialGrading_iff R R).1 (mem_twistedTotalGrading_iff.1 g.property x) with
          h | h
        · exact (hx (by omega)).elim
        · exact h.symm)
    (LinearMap.ext fun g ↦ funLeft_indexExtend (ind := fun x ↦ -ind x) g)

omit [Fintype P] in
private theorem coe_supportedEquiv_apply {q : ℤ} (g : {x // -ind x = q} → R) :
    (supportedEquiv q g : P → R) = indexExtend R R (fun x ↦ -ind x) q g :=
  rfl

/-- An element of degree `q` of the complex of `c`, read as a family on `P` supported on the
generators of degree `q`: its coordinates in the basis of generators, extended by zero. -/
private def matrixComplexXEquiv (q : ℤ) :
    (𝒦).X q ≃ₗ[R] twistedTotalGrading (trivialGrading R R) ind q :=
  (bK q).equivFun.trans (supportedEquiv q)

private theorem matrixComplexXEquiv_basis [DecidableEq P] (q : ℤ) (i : {x // -ind x = q}) :
    (matrixComplexXEquiv c hc hcc q (bK q i) : P → R) = Pi.single i.val 1 := by
  classical
  have hi : (bK q).equivFun (bK q i) = Pi.single i 1 :=
    funext fun j ↦ by
      rw [Module.Basis.equivFun_self, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
  funext x
  rw [matrixComplexXEquiv, LinearEquiv.trans_apply, hi, coe_supportedEquiv_apply]
  by_cases hx : -ind x = q
  · rw [indexExtend_apply_of_eq (ind := fun x ↦ -ind x) _ hx]
    simp [Pi.single_apply, Subtype.ext_iff, eq_comm]
  · rw [indexExtend_apply_of_ne (ind := fun x ↦ -ind x) _ hx,
      Pi.single_eq_of_ne fun h ↦ hx (by rw [h]; exact i.property)]

/-- Read on families on `P`, the differential of the complex of `c` is `g ↦ g ᵥ* c`. -/
private theorem matrixComplexXEquiv_d (q : ℤ) (b : (𝒦).X q) :
    (matrixComplexXEquiv c hc hcc (q + 1) (((𝒦).d q (q + 1)).hom b) : P → R) =
      Matrix.vecMul (matrixComplexXEquiv c hc hcc q b : P → R) c := by
  classical
  have := (bK q).ext (f₁ := Submodule.subtype _ ∘ₗ
      (matrixComplexXEquiv c hc hcc (q + 1)).toLinearMap ∘ₗ ((𝒦).d q (q + 1)).hom)
    (f₂ := c.vecMulLinear ∘ₗ Submodule.subtype _ ∘ₗ (matrixComplexXEquiv c hc hcc q).toLinearMap)
    fun i ↦ by
      funext y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
        gradedMatrixComplex_d_basis, map_sum, map_smul, matrixComplexXEquiv_basis,
        Matrix.vecMulLinear_apply, Matrix.single_one_vecMul,
        Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Matrix.row_apply]
      by_cases hy : -ind y = q + 1
      · rw [Finset.sum_eq_single (⟨y, hy⟩ : {x // -ind x = q + 1})
          (fun k _ hk ↦ by
            split_ifs with h
            · exact (hk (Subtype.ext h.symm)).elim
            · rfl) (by simp)]
        simp
      · rw [Finset.sum_eq_zero fun k _ ↦ by
          split_ifs with h
          · exact (hy (by rw [h]; exact k.property)).elim
          · rfl]
        by_contra h
        exact hy ((hc i y (Ne.symm h)).trans (by rw [i.property]))
  exact congr($this b)

end MatrixComplex

/-! ### The twisted complex of a cocycle acting by scalars -/

namespace TwistingCocycle

variable {R : Type u} {A : Type uA} {M : Type u}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {P : Type u} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM) (m : TwistingCocycle 𝒜 d P ind)
  (c : Matrix P P R) (hc : ∀ x y, c x y ≠ 0 → -ind y = -ind x + 1) (hcc : c * c = 0)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒞" => gradedCochainComplex ℳ dM hM.isHomogeneous fun _ x ↦ hM.sq_zero x

/-- The complex of the graded matrix `c`, the generator `x` sitting in degree `-ind x`. -/
local notation "𝒦" => gradedMatrixComplex (fun x ↦ -ind x) c hc hcc

/-- Its basis of generators in degree `q`. -/
local notation "bK" => gradedMatrixComplexBasis (fun x ↦ -ind x) c hc hcc

/-- The twisted complex of `m`. -/
local notation "𝒯" => m.twistedCochainComplex dM hM

/-- The identification of the terms of the coefficient complex. -/
local notation "eC" => gradedCochainComplexXEquiv (hdeg := hM.isHomogeneous)
  (hsq := fun _ x ↦ hM.sq_zero x)

/-- The identification of the terms of the complex of `c` with families on `P`. -/
local notation "eK" => matrixComplexXEquiv c hc hcc

/-- The identification of the terms of the twisted complex. -/
local notation "eT" => twistedCochainComplexXEquiv m.mem_graded m.twisting hM

variable (ind ℳ) in
/-- The bilinear map `α ⊗ g ↦ (x ↦ g x • α)` on homogeneous pieces. -/
private def tensorLinear (p q n : ℤ) (hpq : p + q = n) :
    ℳ p ⊗[R] twistedTotalGrading (trivialGrading R R) ind q →ₗ[R] twistedTotalGrading ℳ ind n :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun α g ↦ ⟨fun x ↦ (g : P → R) x • (α : M),
      smul_mem_twistedTotalGrading hpq α.property g.property⟩)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ mul_smul _ _ _)

/-- The comparison map from the tensor product to the twisted complex in degree `n`. -/
private def toTwisted (n : ℤ) : (𝒞 ⊗ 𝒦).X n ⟶ (𝒯).X n :=
  mapBifunctorDesc fun p q hpq ↦ ModuleCat.ofHom ((eT n).symm.toLinearMap ∘ₗ
    tensorLinear ind ℳ p q n hpq ∘ₗ TensorProduct.map (eC p).toLinearMap (eK q).toLinearMap)

private theorem eT_toTwisted_ιTensorObj_tmul (p q n : ℤ) (hpq : p + q = n) (a : (𝒞).X p)
    (b : (𝒦).X q) :
    (eT n ((toTwisted hM m c hc hcc n).hom ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b))) :
      P → M) = fun x ↦ (eK q b : P → R) x • (eC p a : M) := by
  have := congr($(ι_mapBifunctorDesc (K₁ := 𝒞) (K₂ := 𝒦) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ) (fun p q hpq ↦ ModuleCat.ofHom ((eT n).symm.toLinearMap ∘ₗ
      tensorLinear ind ℳ p q n hpq ∘ₗ TensorProduct.map (eC p).toLinearMap (eK q).toLinearMap))
    p q hpq).hom (a ⊗ₜ b))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [toTwisted, this]
  simp [tensorLinear]

/-- The generator `x`, in degree `-ind x` of the complex of `c`. -/
private def unitVector (x : P) : (𝒦).X (-ind x) :=
  bK (-ind x) ⟨x, rfl⟩

open scoped Classical in
private theorem eK_unitVector (x : P) :
    (eK (-ind x) (unitVector c hc hcc x) : P → R) = Pi.single x 1 :=
  matrixComplexXEquiv_basis c hc hcc _ _

/-- The coordinate at `x` of an element of degree `n` of the twisted complex, of degree
`n + ind x` in the coefficients. -/
private def coord (n : ℤ) (x : P) : (𝒯).X n →ₗ[R] (𝒞).X (n + ind x) :=
  (eC (n + ind x)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (ℳ (n + ind x))
      ((LinearMap.proj x).comp (twistedTotalGrading ℳ ind n).subtype)
      (fun f ↦ mem_twistedTotalGrading_iff.1 f.property x) ∘ₗ (eT n).toLinearMap

private theorem eC_coord (n : ℤ) (x : P) (f : (𝒯).X n) :
    (eC (n + ind x) (coord hM m n x f) : M) = (eT n f : P → M) x := by
  simp only [coord, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact LinearMap.codRestrict_apply _ _ _

open scoped Classical in
/-- The comparison map from the twisted complex to the tensor product in degree `n`, sending
`α ⊗ x` to `α ⊗ x`, as a linear map. -/
private def fromTwistedLinear (n : ℤ) :
    (𝒯).X n →ₗ[R] (HomologicalComplex.tensorObj 𝒞 𝒦).X n :=
  ∑ x, (ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n (by ring)).hom ∘ₗ
    (TensorProduct.mk R _ _).flip (unitVector c hc hcc x) ∘ₗ coord hM m n x

/-- The comparison map from the twisted complex to the tensor product in degree `n`. -/
private def fromTwisted (n : ℤ) : (𝒯).X n ⟶ (𝒞 ⊗ 𝒦).X n :=
  ModuleCat.ofHom (fromTwistedLinear hM m c hc hcc n)

open scoped Classical in
private theorem fromTwisted_apply (n : ℤ) (f : (𝒯).X n) :
    (fromTwisted hM m c hc hcc n).hom f = ∑ x, (ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n
      (by ring)).hom (coord hM m n x f ⊗ₜ unitVector c hc hcc x) :=
  LinearMap.sum_apply _ _ _

/-- Morphisms out of the tensor product in degree `n` agree once they agree on the tensor products
`a ⊗ b` of homogeneous elements. -/
private theorem tensor_hom_ext {n : ℤ} {Z : ModuleCat.{u} R}
    {φ ψ : (HomologicalComplex.tensorObj 𝒞 𝒦).X n ⟶ Z}
    (h : ∀ p q (hpq : p + q = n) (a : (𝒞).X p) (b : (𝒦).X q),
      φ.hom ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b)) =
        ψ.hom ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b))) :
    φ = ψ :=
  mapBifunctor.hom_ext fun p q hpq ↦ ModuleCat.hom_ext <| TensorProduct.ext' (h p q hpq)

/-- The summand inclusions of the tensor product agree on `a ⊗ b` whatever the names of the
degrees of `a` and `b`. -/
private theorem ιTensorObj_tmul_congr {p q p' q' n : ℤ} (hp : p' = p) (hq : q' = q)
    (hpq : p + q = n) (hpq' : p' + q' = n) (a : (𝒞).X p) (a' : (𝒞).X p') (b : (𝒦).X q)
    (b' : (𝒦).X q')
    (ha : (eC p' a' : M) = eC p a) (hb : (eK q' b' : P → R) = eK q b) :
    (ιTensorObj 𝒞 𝒦 p' q' n hpq').hom (a' ⊗ₜ b') = (ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b) := by
  subst hp hq
  obtain rfl : a' = a := (eC p').injective (Subtype.ext ha)
  obtain rfl : b' = b := (eK q').injective (Subtype.ext hb)
  rfl

open scoped Classical in
/-- On the summand of `x`, the composite of the two comparison maps sends `a ⊗ b` to
`a ⊗ (b x • x)`. -/
private theorem ιTensorObj_coord_tmul_unitVector {p q n : ℤ} (hpq : p + q = n) (a : (𝒞).X p)
    (b : (𝒦).X q) (x : P) :
    (ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n (by ring)).hom
        (coord hM m n x ((toTwisted hM m c hc hcc n).hom ((ιTensorObj 𝒞 𝒦 p q n hpq).hom
          (a ⊗ₜ b))) ⊗ₜ unitVector c hc hcc x) =
      (ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ (eK q).symm
        ⟨(eK q b : P → R) x • Pi.single x 1,
          smul_single_mem_twistedTotalGrading (eK q b).property x⟩) := by
  have hcoord : (eC (n + ind x) (coord hM m n x ((toTwisted hM m c hc hcc n).hom
      ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b)))) : M) = (eK q b : P → R) x • (eC p a : M) := by
    rw [eC_coord, eT_toTwisted_ιTensorObj_tmul]
  rcases (mem_trivialGrading_iff R R).1 (mem_twistedTotalGrading_iff.1 (eK q b).property x)
    with hx | hx
  · -- The generator `x` has degree `q`, so both sides lie in the summand of `(p, q)`.
    have hsingle : (Pi.single x 1 : P → R) ∈ twistedTotalGrading (trivialGrading R R) ind q :=
      single_mem_twistedTotalGrading (by omega)
    have hb : (eK q).symm ⟨(eK q b : P → R) x • Pi.single x 1,
        smul_single_mem_twistedTotalGrading (eK q b).property x⟩ =
        (eK q b : P → R) x • (eK q).symm ⟨Pi.single x 1, hsingle⟩ := by
      rw [← map_smul, SetLike.mk_smul_mk]
    rw [hb, ← TensorProduct.smul_tmul]
    refine ιTensorObj_tmul_congr hM c hc hcc (by omega) (by omega) hpq _ _ _ _ _ ?_ ?_
    · rw [hcoord, map_smul, Submodule.coe_smul]
    · rw [eK_unitVector, LinearEquiv.apply_symm_apply]
  · -- The coordinate `b x` vanishes, and so do both sides.
    have h0 : coord hM m n x ((toTwisted hM m c hc hcc n).hom ((ιTensorObj 𝒞 𝒦 p q n hpq).hom
        (a ⊗ₜ b))) = 0 :=
      (eC (n + ind x)).injective <| Subtype.ext <| by
        rw [hcoord, hx, zero_smul, map_zero, ZeroMemClass.coe_zero]
    have h0' : (⟨(eK q b : P → R) x • Pi.single x 1,
        smul_single_mem_twistedTotalGrading (eK q b).property x⟩ :
          twistedTotalGrading (trivialGrading R R) ind q) = 0 :=
      Subtype.ext (by simp [hx])
    rw [h0, h0', map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]

open scoped Classical in
/-- The comparison in degree `n` is an isomorphism. -/
private def degreeIso (n : ℤ) : (𝒞 ⊗ 𝒦).X n ≅ (𝒯).X n where
  hom := toTwisted hM m c hc hcc n
  inv := fromTwisted hM m c hc hcc n
  hom_inv_id := tensor_hom_ext hM c hc hcc fun p q hpq a b ↦ by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, fromTwisted_apply]
      simp_rw [ιTensorObj_coord_tmul_unitVector hM m c hc hcc hpq a b]
      have key : ∑ x, (⟨(eK q b : P → R) x • Pi.single x 1,
          smul_single_mem_twistedTotalGrading (eK q b).property x⟩ :
            twistedTotalGrading (trivialGrading R R) ind q) = eK q b :=
        Subtype.ext <| funext fun y ↦ by simp [Finset.sum_apply, Pi.single_apply]
      rw [← map_sum, ← TensorProduct.tmul_sum, ← map_sum, key, LinearEquiv.symm_apply_apply]
      exact (ModuleCat.id_apply _ _).symm
  inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun f ↦ (eT n).injective <| Subtype.ext <|
    funext fun y ↦ by
      classical
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      rw [fromTwisted_apply, map_sum, map_sum, Submodule.coe_sum, Finset.sum_apply]
      simp_rw [eT_toTwisted_ιTensorObj_tmul, eC_coord, eK_unitVector]
      simp [Pi.single_apply]

/-- The differential of the tensor product of `a` and `b`, read on families on `P` through the
comparison map: `x ↦ b x • dα + (-1) ^ p • (b ᵥ* c) x • α`, for `α` the element `a` of `ℳ`. -/
private theorem eT_toTwisted_d_ιTensorObj_tmul {p q n : ℤ} (hpq : p + q = n) (a : (𝒞).X p)
    (b : (𝒦).X q) :
    (eT (n + 1) ((toTwisted hM m c hc hcc (n + 1)).hom
        (((HomologicalComplex.tensorObj 𝒞 𝒦).d n (n + 1)).hom
          ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b)))) : P → M) =
      fun x ↦ (eK q b : P → R) x • dM (eC p a : M) +
        (p.negOnePow : ℤ) • (Matrix.vecMul (eK q b : P → R) c x • (eC p a : M)) := by
  rw [d_ιTensorObj_tmul 𝒞 𝒦 hpq (rfl : p + 1 = p + 1) (rfl : q + 1 = q + 1) (by omega) (by omega)]
  simp only [map_add, Units.smul_def, map_zsmul, Submodule.coe_add, Submodule.coe_smul_of_tower,
    eT_toTwisted_ιTensorObj_tmul, gradedCochainComplexXEquiv_d, matrixComplexXEquiv_d,
    ComplexShape.ε_up_ℤ]
  funext x
  simp

/-- The comparison maps commute with the differentials: the Koszul sign `(-1) ^ |α|` of the
twisted differential is the tensor sign of the cochain complexes indexed by `ℤ`. -/
private theorem toTwisted_comm (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    toTwisted hM m c hc hcc n ≫ (𝒯).d n (n + 1) =
      (HomologicalComplex.tensorObj 𝒞 𝒦).d n (n + 1) ≫ toTwisted hM m c hc hcc (n + 1) := by
  refine tensor_hom_ext hM c hc hcc fun p q hpq a b ↦ (eT (n + 1)).injective (Subtype.ext ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    twistedCochainComplexXEquiv_d, eT_toTwisted_ιTensorObj_tmul,
    eT_toTwisted_d_ιTensorObj_tmul]
  funext y
  have hα := (eC p a).property
  simp only [twistedDifferential_apply, map_smul, Matrix.vecMul, dotProduct, hmc]
  congr 1
  rw [Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [koszulTwist_one_eq_negOnePow_smul (R := R) hα, Units.smul_def]
  module

/-- **The twisted complex of a cocycle acting by scalars is a tensor product.** If every entry of
the twisting cocycle `m` acts on the coefficients `(ℳ, dM)` by a scalar, `α · m x y = c x y • α`,
then the twisted complex `ℳ ⊗ ⟨P⟩` is the tensor product of the underlying complex of the
coefficients with the complex of free modules on `P` whose differential has the matrix `c`, the
generator `x` sitting in degree `-ind x` (`TauCeti.gradedMatrixComplex`). It sends `α ⊗ x` to
`α ⊗ x` (`twistedCochainComplexXEquiv_twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul_basis`),
and so does its inverse
(`twistedCochainComplexTensorIso_inv_f_twistedCochainComplexXEquiv_symm_single`). -/
def twistedCochainComplexTensorIso (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) :
    𝒞 ⊗ 𝒦 ≅ 𝒯 :=
  Hom.isoOfComponents (degreeIso hM m c hc hcc) <| by
    rintro n _ rfl
    exact toTwisted_comm hM m c hc hcc hmc n

/-- The isomorphism `twistedCochainComplexTensorIso` sends `α ⊗ x` to `α ⊗ x`: the tensor product of
an element `α` of degree `p` of the coefficients with a generator `x` of degree `q` goes to the
family `Pi.single x α` of total degree `p + q`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul_basis
    [DecidableEq P] (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (p q n : ℤ)
    (hpq : p + q = n) (a : (𝒞).X p) (x : {x // -ind x = q}) :
    (eT n (((twistedCochainComplexTensorIso hM m c hc hcc hmc).hom.f n).hom
        ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ bK q x))) : P → M) =
      Pi.single x.val (eC p a : M) := by
  refine (eT_toTwisted_ιTensorObj_tmul hM m c hc hcc p q n hpq a _).trans (funext fun y ↦ ?_)
  rw [matrixComplexXEquiv_basis]
  rcases eq_or_ne y x.val with rfl | hy
  · simp
  · simp [Pi.single_eq_of_ne hy]

/-- The inverse of `twistedCochainComplexTensorIso` sends `α ⊗ x` to `α ⊗ x`: the family
`Pi.single x α`, for `α` of degree `n + ind x` in the coefficients, goes to the tensor product of
`α` with the generator `x` of degree `-ind x`. -/
@[simp]
theorem twistedCochainComplexTensorIso_inv_f_twistedCochainComplexXEquiv_symm_single
    [DecidableEq P] (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) (x : P)
    (a : (𝒞).X (n + ind x))
    (ha : Pi.single x (eC (n + ind x) a : M) ∈ twistedTotalGrading ℳ ind n) :
    ((twistedCochainComplexTensorIso hM m c hc hcc hmc).inv.f n).hom
        ((eT n).symm ⟨Pi.single x (eC (n + ind x) a : M), ha⟩) =
      (ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n (by ring)).hom (a ⊗ₜ bK (-ind x) ⟨x, rfl⟩) := by
  have hsingle : (eT n).symm ⟨Pi.single x (eC (n + ind x) a : M), ha⟩ =
      ((twistedCochainComplexTensorIso hM m c hc hcc hmc).hom.f n).hom
        ((ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n (by ring)).hom (a ⊗ₜ bK (-ind x) ⟨x, rfl⟩)) :=
    (eT n).symm_apply_eq.2 <| Subtype.ext
      (twistedCochainComplexXEquiv_twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul_basis hM m
        c hc hcc hmc _ _ n _ a ⟨x, rfl⟩).symm
  rw [hsingle, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    Iso.hom_inv_id, HomologicalComplex.id_f]
  exact ModuleCat.id_apply _ _

/-- **The Künneth theorem for a twisted complex of a cocycle acting by scalars.** Over a semisimple
ring, for instance a field, the cross products of the homology of the coefficients with the
homology of the complex of the graded matrix `c` assemble into an isomorphism
`⨁_{p + q = n} Hᵖ(ℳ) ⊗ H^q(𝒦_c) ≅ Hⁿ(ℳ ⊗ ⟨P⟩)`: the Künneth map
`HomologicalComplex.homologyKunneth`, followed by the map in homology of
`twistedCochainComplexTensorIso`. -/
def twistedHomologyKunnethIso [IsSemisimpleRing R]
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (𝒞).homology p) (fun q ↦ (𝒦).homology q) n ≅
      (𝒯).homology n :=
  asIso (homologyKunneth 𝒞 𝒦 n) ≪≫
    homologyMapIso (twistedCochainComplexTensorIso hM m c hc hcc hmc) n

/-- On the summand `Hᵖ(ℳ) ⊗ H^q(𝒦_c)`, the Künneth isomorphism is the cross product followed by the
map in homology of `twistedCochainComplexTensorIso`. -/
@[reassoc (attr := simp)]
theorem ι_twistedHomologyKunnethIso_hom [IsSemisimpleRing R]
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (𝒞).homology p) (fun q ↦ (𝒦).homology q) p q n hpq ≫
        (twistedHomologyKunnethIso hM m c hc hcc hmc n).hom =
      homologyCross 𝒞 𝒦 p q n hpq ≫
        homologyMap (twistedCochainComplexTensorIso hM m c hc hcc hmc).hom n := by
  simp [twistedHomologyKunnethIso]

end TwistingCocycle

/-! ### The augmented cocycle -/

namespace TwistingCocycle

variable {R : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type u} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (m : TwistingCocycle 𝒜 d P ind) (e : DGAlgAugmentation h)

/-- The **augmented matrix** of a twisting cocycle: the matrix of the augmentations `ε(m x y)` of
its entries, the entries of `ε ∘ m` read as scalars. -/
def augmentedMatrix : Matrix P P R :=
  Matrix.of fun x y ↦ e (m.m x y)

@[simp]
theorem augmentedMatrix_apply (x y : P) : m.augmentedMatrix e x y = e (m.m x y) :=
  (rfl)

/-- The augmented matrix vanishes outside index difference one, where the entries of `m` have
degree zero. -/
theorem augmentedMatrix_eq_zero {x y : P} (hxy : ind y + 1 ≠ ind x) :
    m.augmentedMatrix e x y = 0 :=
  e.map_eq_zero_of_mem_ne_zero (m.mem_graded x y) (by omega)

/-- The augmented matrix raises the degree `-ind` by one: this is the degree hypothesis of
`TauCeti.gradedMatrixComplex`. -/
theorem augmentedMatrix_degree {x y : P} (hxy : m.augmentedMatrix e x y ≠ 0) :
    -ind y = -ind x + 1 := by
  by_contra h
  exact hxy (m.augmentedMatrix_eq_zero e (by omega))

/-- **The augmented matrix squares to zero**: the augmentation of the twisting equation, in which
only the terms of index difference one survive, each with the sign `-1`. -/
theorem augmentedMatrix_mul_self : m.augmentedMatrix e * m.augmentedMatrix e = 0 := by
  ext x y
  have htw := congrArg e (m.twisting x y)
  rw [e.map_d, map_sum] at htw
  have hterm (z : P) : e ((ind x - ind z).negOnePow • (m.m x z * m.m z y)) =
      -(m.augmentedMatrix e x z * m.augmentedMatrix e z y) := by
    rw [Units.smul_def, map_zsmul, map_mul]
    by_cases hz : ind z + 1 = ind x
    · rw [show ind x - ind z = 1 by omega, Int.negOnePow_one]
      simp
    · have hz0 : e (m.m x z) = 0 := m.augmentedMatrix_eq_zero e hz
      simp [hz0]
  simp_rw [hterm, Finset.sum_neg_distrib] at htw
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact neg_eq_zero.1 htw.symm

/-- The **augmented complex** of a twisting cocycle: the complex of free modules on `P` whose
differential is the augmented matrix `ε(m x y)`. For the Barraud–Cornea cocycle of a Morse
function it is the complex of augmented counts of trajectories. -/
abbrev augmentedCochainComplex : CochainComplex (ModuleCat.{u} R) ℤ :=
  gradedMatrixComplex (fun x ↦ -ind x) (m.augmentedMatrix e)
    (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)

variable {M : Type u} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM)

/-- The entries of `ε ∘ m` act on every module by the entries of the augmented matrix. -/
theorem op_smul_map_trivialAction_m (x y : P) (α : M) :
    op ((m.map e.trivialAction).m x y) • α = m.augmentedMatrix e x y • α := by
  rw [map_m, DGAlgAugmentation.trivialAction_apply, ← MulOpposite.algebraMap_apply,
    algebraMap_smul, augmentedMatrix_apply]

/-- **The twisted complex of `ε ∘ m` is a tensor product**: for every differential graded right
module `(ℳ, dM)`, the twisted complex of the image `ε ∘ m` of `m` under the trivial action of an
augmentation `ε` is the tensor product of the underlying complex of `ℳ` with the augmented complex
of `m`. Composed with `twistedCochainComplexTrivialActionIso`, this describes the twisted complex
of `m` itself with coefficients acted on trivially through `ε`. -/
def mapTrivialActionTensorIso :
    gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x) ⊗
        m.augmentedCochainComplex e ≅
      (m.map e.trivialAction).twistedCochainComplex dM hM :=
  twistedCochainComplexTensorIso hM (m.map e.trivialAction) (m.augmentedMatrix e)
    (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)
    (m.op_smul_map_trivialAction_m e)

/-- The isomorphism `mapTrivialActionTensorIso` sends `α ⊗ x` to `α ⊗ x`. -/
@[simp]
theorem twistedCochainComplexXEquiv_mapTrivialActionTensorIso_hom_f_ιTensorObj_tmul_basis
    [DecidableEq P] (p q n : ℤ) (hpq : p + q = n)
    (a : (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).X p)
    (x : {x // -ind x = q}) :
    (twistedCochainComplexXEquiv (m.map e.trivialAction).mem_graded
        (m.map e.trivialAction).twisting hM n
        (((m.mapTrivialActionTensorIso e hM).hom.f n).hom
          ((ιTensorObj (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x))
            (m.augmentedCochainComplex e) p q n hpq).hom
              (a ⊗ₜ gradedMatrixComplexBasis _ _ _ _ q x))) : P → M) =
      Pi.single x.val (gradedCochainComplexXEquiv p a : M) :=
  twistedCochainComplexXEquiv_twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul_basis _ _ _ _ _
    _ p q n hpq a x

/-- The inverse of `mapTrivialActionTensorIso` sends `α ⊗ x` to `α ⊗ x`. -/
@[simp]
theorem mapTrivialActionTensorIso_inv_f_twistedCochainComplexXEquiv_symm_single [DecidableEq P]
    (n : ℤ) (x : P)
    (a : (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).X (n + ind x))
    (ha : Pi.single x (gradedCochainComplexXEquiv (n + ind x) a : M) ∈
      twistedTotalGrading ℳ ind n) :
    (((m.mapTrivialActionTensorIso e hM).inv.f n).hom
        ((twistedCochainComplexXEquiv (m.map e.trivialAction).mem_graded
          (m.map e.trivialAction).twisting hM n).symm
            ⟨Pi.single x (gradedCochainComplexXEquiv (n + ind x) a : M), ha⟩)) =
      (ιTensorObj (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x))
        (m.augmentedCochainComplex e) (n + ind x) (-ind x) n (by ring)).hom
          (a ⊗ₜ gradedMatrixComplexBasis _ _ _ _ (-ind x) ⟨x, rfl⟩) :=
  twistedCochainComplexTensorIso_inv_f_twistedCochainComplexXEquiv_symm_single _ _ _ _ _ _ n x a ha

/-- **The Künneth theorem for the twisted complex of `ε ∘ m`.** Over a semisimple ring, for
instance a field, `⨁_{p + q = n} Hᵖ(ℳ) ⊗ H^q(𝒦_{ε ∘ m}) ≅ Hⁿ(ℳ ⊗_{ε ∘ m} ⟨P⟩)`, where `𝒦_{ε ∘ m}`
is the augmented complex of `m`: the Künneth isomorphism `twistedHomologyKunnethIso` of `ε ∘ m` with
the augmented matrix. -/
def mapTrivialActionHomologyKunnethIso [IsSemisimpleRing R] (n : ℤ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).homology p)
        (fun q ↦ (m.augmentedCochainComplex e).homology q) n ≅
      ((m.map e.trivialAction).twistedCochainComplex dM hM).homology n :=
  twistedHomologyKunnethIso hM (m.map e.trivialAction) (m.augmentedMatrix e)
    (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)
    (m.op_smul_map_trivialAction_m e) n

/-- On the summand `Hᵖ(ℳ) ⊗ H^q(𝒦_{ε ∘ m})`, the Künneth isomorphism of `ε ∘ m` is the cross product
followed by the map in homology of `mapTrivialActionTensorIso`. -/
@[reassoc (attr := simp)]
theorem ι_mapTrivialActionHomologyKunnethIso_hom [IsSemisimpleRing R] (p q n : ℤ)
    (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).homology p)
        (fun q ↦ (m.augmentedCochainComplex e).homology q) p q n hpq ≫
        (m.mapTrivialActionHomologyKunnethIso e hM n).hom =
      homologyCross _ _ p q n hpq ≫ homologyMap (m.mapTrivialActionTensorIso e hM).hom n :=
  ι_twistedHomologyKunnethIso_hom _ _ _ _ _ _ p q n hpq

end TwistingCocycle

end TauCeti
