/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.Algebra.Module.Filtration.HodgeNumber
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.ExteriorPower
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.ChangeBasis
import TauCeti.Algebra.Module.Filtration.Basis
import TauCeti.LinearAlgebra.Alternating.BaseChange
import TauCeti.LinearAlgebra.Basis.Filtration
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The weight filtration of a cocharacter in a tower of scalar extensions

Let `G = Spec H` be an affine group over `E`, let `K / L / E` be a tower of commutative rings, for
instance of fields, and let `l` be a cocharacter of `G` over `K`. For a representation `V` of `G`
the weights of `l` filter `K ⊗[E] V`. This file transports the filtration to `K ⊗[L] (L ⊗[E] V)`
along the canonical isomorphism. In this form it is a filtration of the scalar extension of the
`L`-module `L ⊗[E] V`, and a basis of `L ⊗[E] V` whose extension to `K` consists of weight vectors
describes it.

## Main definitions

* `BialgHom.towerWeightFiltration`: the weight filtration of `l` on `K ⊗[L] (L ⊗[E] V)`.

## Main results

* `BialgHom.mem_towerWeightFiltration`, `BialgHom.one_tmul_mem_towerWeightFiltration`: membership,
  in general and for the elements `1 ⊗ x`.
* `BialgHom.iSup_towerWeightFiltration_eq_top`, `BialgHom.iInf_towerWeightFiltration_eq_bot`: the
  filtration is exhaustive and separated.
* `BialgHom.towerWeightFiltration_antitone`, `BialgHom.eventually_towerWeightFiltration_eq_top`,
  `BialgHom.eventually_towerWeightFiltration_eq_bot`: the filtration is decreasing, and if `V` is
  finitely generated, it is everything in small degrees and vanishes in large degrees.
* `BialgHom.towerWeightFiltration_eq_span`: the filtration from a basis of `L ⊗[E] V` whose
  extension to `K` consists of weight vectors.
* `BialgHom.hasFiltrationType_towerWeightFiltration`: the type of the filtration consists of the
  weights of any basis of `K ⊗[E] V` which consists of weight vectors.
* `BialgHom.hasFiltrationType_towerWeightFiltration_groupLike`: the type of the filtration on the
  representation given by a character.
* `BialgHom.one_tmul_mem_towerWeightFiltration_exteriorPower`: the wedge of a basis of a subspace
  `P` of `L ⊗[E] V` lies in the step whose index is the Hodge number of the filtration induced on
  `P`.
* `BialgHom.hodgeNumber_towerWeightFiltration`: the Hodge number of the filtration of
  `K ⊗[L] (L ⊗[E] V)` is the pairing of `l` with the determinant character of `V`.
* `BialgHom.towerWeightFiltration_le_comap`: morphisms of representations preserve the filtration.
* `BialgHom.towerWeightFiltration_eq_comap_of_injective`: the filtration on a subrepresentation, for
  `K` flat over `E`.
* `BialgHom.towerWeightFiltration_corestrict`: the filtration on the restriction of a representation
  along a homomorphism of groups.
-/

public section

open Module TauCeti
open scoped TensorProduct

attribute [local instance] Comodule.baseChange

namespace BialgHom

variable {E : Type*} (L : Type*) {K H : Type*} [CommSemiring E] [CommSemiring L]
  [Algebra E L] [CommSemiring K]
  [Algebra E K] [Algebra L K] [IsScalarTower E L K]

variable [Semiring H] [Bialgebra E H] (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) (V : Type*)
  [AddCommMonoid V] [Module E V] [Comodule E H V]

/-- The weight filtration of a cocharacter `l` over `K` on `K ⊗[L] (L ⊗[E] V)`, for a representation
`V` over `E`: the preimage of its weight filtration on `K ⊗[E] V`. -/
noncomputable def towerWeightFiltration (i : ℤ) : Submodule K (K ⊗[L] (L ⊗[E] V)) :=
  (l.weightFiltration (K ⊗[E] V) i).comap
    (TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V).toLinearMap

variable {L V}

/-- An element lies in step `i` if and only if its image in `K ⊗[E] V` lies in step `i` of the
weight filtration of `l`. -/
@[simp]
theorem mem_towerWeightFiltration {i : ℤ} {x : K ⊗[L] (L ⊗[E] V)} :
    x ∈ l.towerWeightFiltration L V i ↔
      TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V x ∈
        l.weightFiltration (K ⊗[E] V) i :=
  Iff.rfl

/-- For `x` in `L ⊗[E] V`, the element `1 ⊗ x` lies in step `i` if and only if the image of `x` in
`K ⊗[E] V` lies in step `i` of the weight filtration of `l`. -/
theorem one_tmul_mem_towerWeightFiltration {i : ℤ} {x : L ⊗[E] V} :
    1 ⊗ₜ x ∈ l.towerWeightFiltration L V i ↔
      (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V x ∈
        l.weightFiltration (K ⊗[E] V) i := by
  rw [mem_towerWeightFiltration,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul]

variable (L V) in
/-- The filtration is decreasing. -/
theorem towerWeightFiltration_antitone : Antitone (l.towerWeightFiltration L V) :=
  fun _ _ h ↦ Submodule.comap_mono (l.weightFiltration_antitone _ h)

variable (L V) in
/-- The filtration is exhaustive: its steps span `K ⊗[L] (L ⊗[E] V)`. -/
@[simp]
theorem iSup_towerWeightFiltration_eq_top : ⨆ i, l.towerWeightFiltration L V i = ⊤ := by
  simp only [towerWeightFiltration, Submodule.comap_equiv_eq_map_symm, ← Submodule.map_iSup,
    l.iSup_weightFiltration_eq_top, Submodule.map_top, LinearEquiv.range]

variable (L V) in
/-- The filtration is separated: only zero lies in every step. -/
@[simp]
theorem iInf_towerWeightFiltration_eq_bot : ⨅ i, l.towerWeightFiltration L V i = ⊥ := by
  simp only [towerWeightFiltration, ← Submodule.comap_iInf, l.iInf_weightFiltration_eq_bot,
    Submodule.comap_bot, LinearEquiv.ker]

variable (L V) in
/-- On a finitely generated representation the filtration is everything in small degrees. -/
theorem eventually_towerWeightFiltration_eq_top [Module.Finite E V] :
    ∀ᶠ i in Filter.atBot, l.towerWeightFiltration L V i = ⊤ := by
  filter_upwards [l.eventually_weightFiltration_eq_top (K ⊗[E] V)] with i hi
  rw [towerWeightFiltration, hi, Submodule.comap_top]

variable (L V) in
/-- On a finitely generated representation the filtration vanishes in large degrees. -/
theorem eventually_towerWeightFiltration_eq_bot [Module.Finite E V] :
    ∀ᶠ i in Filter.atTop, l.towerWeightFiltration L V i = ⊥ := by
  filter_upwards [l.eventually_weightFiltration_eq_bot (K ⊗[E] V)] with i hi
  rw [towerWeightFiltration, hi, Submodule.comap_bot, LinearEquiv.ker]

/-- **The filtration in a basis.** Let `e` be a basis of `L ⊗[E] V` such that the image of `e j` in
`K ⊗[E] V` has weight `w j`. Then step `i` is spanned by the `e j` with `i ≤ w j`. -/
theorem towerWeightFiltration_eq_span {ι : Type*} (e : Basis ι L (L ⊗[E] V)) {w : ι → ℤ}
    (he : ∀ j, (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V (e j) ∈
      l.cocharacterWeightSpace (K ⊗[E] V) (w j)) (i : ℤ) :
    l.towerWeightFiltration L V i = Submodule.span K (e.baseChange K '' {j | i ≤ w j}) := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V
  have hc (j : ι) : (e.baseChange K).map c j =
      (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V (e j) := by
    simp [c, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor]
  ext x
  rw [mem_towerWeightFiltration, ((e.baseChange K).map c).weightFiltration_eq_span l
    fun j ↦ by rw [hc]; exact he j, Basis.mem_span_image, Basis.mem_span_image, Basis.map_repr]
  simp [c]

/-- Morphisms of representations preserve the filtration. -/
theorem towerWeightFiltration_le_comap {W : Type*} [AddCommMonoid W] [Module E W]
    [Comodule E H W] (f : Comodule.Hom E H V W) (i : ℤ) :
    l.towerWeightFiltration L V i ≤
      (l.towerWeightFiltration L W i).comap ((f.toLinearMap.baseChange L).baseChange K) :=
  fun x hx ↦ by
    rw [mem_towerWeightFiltration] at hx
    have h := l.map_mem_weightFiltration (f.baseChange K) hx
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.Hom.baseChange_toLinearMap] at h
    simpa [LinearMap.baseChange_baseChange] using h

/-- If `K` is flat over `E`, the filtration on a subrepresentation is induced by the filtration on
the representation. -/
theorem towerWeightFiltration_eq_comap_of_injective [Module.Flat E K] {W : Type*}
    [AddCommMonoid W] [Module E W]
    [Comodule E H W] (f : Comodule.Hom E H V W) (hf : Function.Injective f) (i : ℤ) :
    l.towerWeightFiltration L V i =
      (l.towerWeightFiltration L W i).comap ((f.toLinearMap.baseChange L).baseChange K) := by
  have hinj : Function.Injective (f.baseChange K) := by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.Hom.baseChange_toLinearMap]
    exact Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  ext x
  simp [l.weightFiltration_eq_comap_of_injective (f.baseChange K) hinj,
    LinearMap.baseChange_baseChange]

/-- The filtration on the restriction of a representation along a homomorphism of groups is that of
the composite cocharacter. -/
@[simp]
theorem towerWeightFiltration_corestrict {H' : Type*} [Semiring H'] [Bialgebra E H']
    (l : K ⊗[E] H' →ₐc[K] LaurentPolynomial K) (φ : H →ₐc[E] H') (i : ℤ) :
    (letI : Comodule E H' V := Comodule.Corestrict φ.toCoalgHom
     l.towerWeightFiltration L V i) =
      (l.comp (Bialgebra.TensorProduct.map (.id K K) φ)).towerWeightFiltration L V i := by
  let : Comodule E H' V := Comodule.Corestrict φ.toCoalgHom
  rw [towerWeightFiltration, towerWeightFiltration, ← weightFiltration_corestrict,
    Comodule.baseChange_corestrict, Bialgebra.TensorProduct.map_toCoalgHom,
    BialgHom.id_toCoalgHom]

/-- **The type of the filtration.** If `K ⊗[E] V` has a finite basis of vectors of weights `w j` for
`l`, then the filtration of `K ⊗[L] (L ⊗[E] V)` by the weights of `l` has type `w`. -/
theorem hasFiltrationType_towerWeightFiltration {E L K H V ι : Type*} [CommRing E] [CommRing L]
    [Algebra E L] [Field K] [Algebra E K] [Algebra L K] [IsScalarTower E L K] [Semiring H]
    [Bialgebra E H] (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) [AddCommGroup V] [Module E V]
    [Comodule E H V] [Fintype ι] (e : Basis ι K (K ⊗[E] V)) {w : ι → ℤ}
    (he : ∀ j, e j ∈ l.cocharacterWeightSpace (K ⊗[E] V) (w j)) :
    HasFiltrationType (l.towerWeightFiltration L V) w := by
  unfold towerWeightFiltration
  simpa only [← e.weightFiltration_eq_span l he] using
    (e.hasFiltrationType_span w).comap_linearEquiv
      (TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V)

/-- **The filtration of a character.** If `l` maps the character `χ` of `G` over `E` to `Tⁿ`, then
the filtration for the representation of `G` on `E` by `χ` has the type `n`. -/
theorem hasFiltrationType_towerWeightFiltration_groupLike {E L K H : Type*} [CommRing E]
    [CommRing L] [Algebra E L] [Field K] [Algebra E K] [Algebra L K] [IsScalarTower E L K]
    [Semiring H] [Bialgebra E H] (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) (χ : GroupLike E H)
    {n : ℤ} (hn : l (1 ⊗ₜ χ.val) = LaurentPolynomial.T n) :
    letI : Comodule E H E := Comodule.groupLike χ
    HasFiltrationType (l.towerWeightFiltration L E) fun _ : Unit ↦ n := by
  let _ : Comodule E H E := Comodule.groupLike χ
  refine l.hasFiltrationType_towerWeightFiltration
    ((Basis.singleton Unit E).baseChange K) fun j ↦ ?_
  rw [Basis.baseChange_apply, l.mem_cocharacterWeightSpace, Comodule.baseChange_coact,
    Comodule.baseChangeCoact_tmul, Comodule.groupLike_coact_apply]
  simp [hn]

section ExteriorPower

attribute [local instance] Comodule.exteriorPower

/-- **The determinant line of a subspace in the filtration.** Let `p` be a basis of a subspace `P`
of `L ⊗[E] V` with `r` members. The wedge of the `p i`, read in `L ⊗[E] ⋀[E]^r V`, lies in the step
of the filtration for `⋀[E]^r V` whose index is the Hodge number of the filtration induced on
`K ⊗[L] P`. -/
theorem one_tmul_mem_towerWeightFiltration_exteriorPower {E L K H V : Type*} [CommRing E] [Field L]
    [Algebra E L] [Field K] [Algebra E K] [Algebra L K] [IsScalarTower E L K] [CommSemiring H]
    [Bialgebra E H] [AddCommGroup V] [Module E V] [Comodule E H V]
    (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) {P : Submodule L (L ⊗[E] V)} {r : ℕ}
    (p : Basis (Fin r) L P) :
    1 ⊗ₜ (exteriorPower.baseChangeEquiv E V L r).symm
        (exteriorPower.ιMulti L r (P.subtype ∘ p)) ∈
      l.towerWeightFiltration L (⋀[E]^r V)
        (hodgeNumber fun i ↦ (l.towerWeightFiltration L V i).comap (P.subtype.baseChange K)) := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V
  let j := P.subtype.baseChange K
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap _ P.injective_subtype
  have := Module.Finite.of_basis (p.baseChange K)
  obtain rfl : finrank K (K ⊗[L] P) = r := by simpa using finrank_eq_card_basis (p.baseChange K)
  -- choose a basis of `K ⊗ P` adapted to the induced filtration
  obtain ⟨e, w, he⟩ := exists_basis_jump_of_antitone
    (fun i ↦ (l.towerWeightFiltration L V i).comap j)
    (fun _ _ h ↦ Submodule.comap_mono (l.towerWeightFiltration_antitone L V h))
    (Submodule.eq_top_iff'.2 fun x ↦ by
      obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _
        (l.towerWeightFiltration_antitone L V).directed_le).1
          ((l.iSup_towerWeightFiltration_eq_top L V).ge (Submodule.mem_top (x := j x)))
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_comap.2 hi))
    (by rw [← Submodule.comap_iInf, l.iInf_towerWeightFiltration_eq_bot L V, Submodule.comap_bot,
      LinearMap.ker_eq_bot.2 hj])
  have hjump : (fun i ↦ (l.towerWeightFiltration L V i).comap j) = e.jumpFiltration w :=
    funext fun i ↦ Submodule.ext fun x ↦ by rw [he, Basis.mem_jumpFiltration_iff]
  have hew (i) : c (j (e i)) ∈ l.weightFiltration (K ⊗[E] V) (w i) :=
    l.mem_towerWeightFiltration.1 (basis_mem_of_adapted he (k := i) le_rfl)
  have hp (i) : (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V (p i : L ⊗[E] V) =
      (c.toLinearMap ∘ₗ j) (p.baseChange K i) := by
    simp [c, j, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor]
  -- the two wedges differ by the determinant of the change of basis
  have hdet := congrArg (exteriorPower.map _ (c.toLinearMap ∘ₗ j))
    (e.exteriorPower_ιMulti_eq_det_smul (p.baseChange K))
  rw [map_smul, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti] at hdet
  rw [hjump, Basis.hodgeNumber_jumpFiltration, l.one_tmul_mem_towerWeightFiltration,
    exteriorPower.rTensor_baseChangeEquiv_symm_ιMulti]
  simp only [Function.comp_def, P.subtype_apply, hp] at hdet ⊢
  rw [hdet, map_smul]
  exact Submodule.smul_mem _ _ (l.baseChangeEquiv_symm_ιMulti_mem_weightFiltration hew)

end ExteriorPower

/-- **The Hodge number is the weight of the determinant.** Let `V` have a finite basis `e`. If `l`
maps the determinant of the coefficient matrix of `V`, a character of `G`, to `Tⁿ`, then `n` is the
Hodge number of the filtration of `K ⊗[L] (L ⊗[E] V)` by the weights of `l`. -/
theorem hodgeNumber_towerWeightFiltration {E L K H V ι : Type*} [CommRing E] [CommRing L]
    [Algebra E L] [Field K] [Algebra E K] [Algebra L K] [IsScalarTower E L K] [CommRing H]
    [Bialgebra E H] (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) [AddCommGroup V] [Module E V]
    [Comodule E H V] [Fintype ι] [DecidableEq ι] (e : Basis ι E V) {n : ℤ}
    (hn : l (1 ⊗ₜ (Comodule.coefficientMatrix (C := H) e).det) = LaurentPolynomial.T n) :
    hodgeNumber (l.towerWeightFiltration L V) = n := by
  classical
  have := Module.Finite.of_basis e
  obtain ⟨κ, _, c, wt, hc⟩ := l.exists_basis_mem_cocharacterWeightSpace (K ⊗[E] V)
  rw [(l.hasFiltrationType_towerWeightFiltration c hc).hodgeNumber_eq]
  have h := c.map_det_coefficientMatrix_eq_T l hc
  have hdet : ((Comodule.coefficientMatrix (C := H) e).map (TensorProduct.mk E K H 1)).det =
      1 ⊗ₜ (Comodule.coefficientMatrix (C := H) e).det :=
    (AlgHom.map_det (Algebra.TensorProduct.includeRight : H →ₐ[E] K ⊗[E] H) _).symm
  rw [c.det_coefficientMatrix_eq (e.baseChange K), Comodule.coefficientMatrix_baseChange, hdet,
    hn] at h
  exact (AddMonoidAlgebra.single_left_injective one_ne_zero h).symm

end BialgHom
