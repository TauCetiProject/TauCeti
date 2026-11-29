/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Points
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.CoordinateIso
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# The splitting of the Deligne torus over `ℂ`

Building on the point-level splitting `TauCeti.DeligneTorus.complexSplitting`
(`TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Points`) and the canonical coordinate-ring splitting
`TauCeti.DeligneTorus.splittingBialgEquiv : ℂ ⊗[ℝ] S ≃ₐc[ℂ] ℂ[ℤ²]`
(`TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Coordinate`), this file derives:

* the rank-two split-torus isomorphism
  `TauCeti.DeligneTorus.baseChangeSplitTorusBialgEquiv` and
  `TauCeti.DeligneTorus.baseChangeSplitTorusIso` by composing `splittingBialgEquiv.symm` with the
  index reindexing `Finsupp.uliftFinTwoAddEquiv`;
* the Laurent-tensor presentation
  `TauCeti.DeligneTorus.baseChangeComplexBialgEquiv`
  (`baseChangeComplex ≃ₐc[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] ℂ[T;T⁻¹]`) by composing with
  `TauCeti.SplitTorus.rankTwoTensorBialgEquiv`;
* the fact that `S` is a rank-two algebraic torus over `ℝ`
  (`TauCeti.DeligneTorus.torusCommHopfAlgProperty_S`) that is not split over `ℝ`
  (`TauCeti.DeligneTorus.not_splitTorusCommHopfAlgProperty_S`), since `S(ℝ) ≃* ℂˣ` contains the
  order-four element `I`, whereas in any product `σ → ℝˣ` every element `g` satisfying `g ^ 4 = 1`
  already satisfies `g ^ 2 = 1` (`TauCeti.DeligneTorus.isEmpty_realPoints_mulEquiv_pi`).

## Main definitions

* `TauCeti.DeligneTorus.baseChangeComplex`: the base change of `S` from `ℝ` to `ℂ` as a
  finite-type commutative Hopf `ℂ`-algebra, with point identification
  `TauCeti.DeligneTorus.baseChangeComplexPointsMulEquiv`.
* `TauCeti.DeligneTorus.baseChangeSplitTorusBialgEquiv`,
  `TauCeti.DeligneTorus.baseChangeSplitTorusIso`: the coordinate bialgebra isomorphism and
  categorical isomorphism identifying `baseChangeComplex` with the rank-two split torus, derived
  from `TauCeti.DeligneTorus.splittingBialgEquiv`.
* `TauCeti.DeligneTorus.baseChangeComplexBialgEquiv`: the coordinate bialgebra splitting
  `baseChangeComplex ≃ₐc[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] ℂ[T;T⁻¹]`, derived from
  `TauCeti.DeligneTorus.splittingBialgEquiv`.

## Main results

* `TauCeti.DeligneTorus.baseChangeSplitTorusBialgEquiv_single`,
  `TauCeti.DeligneTorus.baseChangeComplexBialgEquiv_splittingBialgEquiv_symm_single`: explicit
  monomial comparison with `TauCeti.DeligneTorus.splittingBialgEquiv`.
* `TauCeti.DeligneTorus.pointsMulEquiv_mapDomain_baseChangeSplitTorusIso`: point compatibility for
  `baseChangeSplitTorusIso`.
* `TauCeti.DeligneTorus.mapDomain_baseChangeComplexBialgEquiv` and
  `TauCeti.DeligneTorus.mapDomain_baseChangeComplexBialgEquiv_symm`: point compatibility in both
  directions for `baseChangeComplexBialgEquiv`.
* `TauCeti.DeligneTorus.infinite_isOfFinOrder_realPoints`: `S(ℝ)` has infinitely many elements of
  finite order.
* `TauCeti.DeligneTorus.torusCommHopfAlgProperty_S` and
  `TauCeti.DeligneTorus.not_splitTorusCommHopfAlgProperty_S`: `S` is a non-split algebraic torus
  over `ℝ`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Hodge structures as representations of
  `S`*, p. 26, displays (20)–(23).
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki, exposé 389 (1971), §1.
-/

public section

open CategoryTheory WithConv TauCeti.Algebra
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.DeligneTorus

/-! ### Coordinate bialgebra splitting over `ℂ` -/

section SchemeSplitting

/-- **The base change of the Deligne torus `S` from `ℝ` to `ℂ`**, as a finite-type commutative Hopf
`ℂ`-algebra. -/
noncomputable abbrev baseChangeComplex : FiniteTypeCommHopfAlgCat.{0, 0} ℂ :=
  FiniteTypeCommHopfAlgCat.baseChange (K := ℂ) (FiniteTypeCommHopfAlgCat.of ℝ S)

/-- **Points of the base-changed Deligne torus `S_ℂ`** over a commutative `ℂ`-algebra `R` with
compatible `ℝ`-algebra structure identify with the `R`-points of `S`. -/
noncomputable abbrev baseChangeComplexPointsMulEquiv (R : Type*) [CommRing R] [Algebra ℝ R]
    [Algebra ℂ R] [IsScalarTower ℝ ℂ R] :
    WithConv (baseChangeComplex →ₐ[ℂ] R) ≃* WithConv (S →ₐ[ℝ] R) :=
  (AlgHom.baseChangePointsMulEquiv (k := ℝ) (K := ℂ)
    (A := FiniteTypeCommHopfAlgCat.of ℝ S) (R := R)).symm

/-- Evaluating a base-changed `R`-point `g` of `baseChangeComplex` at
`splittingBialgEquiv.symm (MonoidAlgebra.single pq 1)` equals the character `characterGroup R pq`
at the corresponding `R`-point `baseChangeComplexPointsMulEquiv R g` of `S`, coerced to `R`. -/
theorem ofConv_splittingBialgEquiv_symm_single {R : Type*} [CommRing R] [Algebra ℝ R]
    [Algebra ℂ R] [IsScalarTower ℝ ℂ R] (g : WithConv (baseChangeComplex →ₐ[ℂ] R))
    (pq : Multiplicative (ℤ × ℤ)) :
    g.ofConv (splittingBialgEquiv.symm (MonoidAlgebra.single pq 1)) =
      (characterGroup R pq (baseChangeComplexPointsMulEquiv R g) : R) := by
  have hg := liftEquiv_splittingBialgEquiv_symm_single (baseChangeComplexPointsMulEquiv R g) pq
  simpa only [baseChangeComplexPointsMulEquiv, AlgHom.baseChangePointsMulEquiv_symm_ofConv,
    Equiv.apply_symm_apply] using hg

/-- Coordinate bialgebra isomorphism identifying the rank-two split torus with `baseChangeComplex`,
derived from the canonical splitting `splittingBialgEquiv`. -/
noncomputable def baseChangeSplitTorusBialgEquiv :
    MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin 2) →₀ ℤ)) ≃ₐc[ℂ] baseChangeComplex :=
  (MonoidAlgebra.domCongrBialgEquiv ℂ ℂ
    (AddEquiv.toMultiplicative (Finsupp.uliftFinTwoAddEquiv ℤ))).trans
    splittingBialgEquiv.symm

/-- On standard monomials, `baseChangeSplitTorusBialgEquiv` agrees with `splittingBialgEquiv.symm`
under `Finsupp.uliftFinTwoAddEquiv`. -/
@[simp]
theorem baseChangeSplitTorusBialgEquiv_single
    (m : Multiplicative (ULift.{0} (Fin 2) →₀ ℤ)) (r : ℂ) :
    baseChangeSplitTorusBialgEquiv (MonoidAlgebra.single m r) =
      splittingBialgEquiv.symm
        (MonoidAlgebra.single (.ofAdd (m.toAdd ⟨0⟩, m.toAdd ⟨1⟩)) r) := by
  rw [baseChangeSplitTorusBialgEquiv, BialgEquiv.trans_apply]
  exact congrArg splittingBialgEquiv.symm <| by
    change MonoidAlgebra.domCongr ℂ ℂ
        (AddEquiv.toMultiplicative (Finsupp.uliftFinTwoAddEquiv ℤ))
        (MonoidAlgebra.single m r) = _
    simp

/-- **Isomorphism between the base change of `S` to `ℂ` and the rank-two split torus.** -/
noncomputable def baseChangeSplitTorusIso :
    DiagonalizableGroup.coordinateRing ℂ (SplitTorus.characterGroup (ULift.{0} (Fin 2))) ≅
      baseChangeComplex :=
  ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk baseChangeSplitTorusBialgEquiv)

/-- The forward bialgebra morphism underlying `baseChangeSplitTorusIso` is
`baseChangeSplitTorusBialgEquiv`. -/
theorem baseChangeSplitTorusIso_hom_hom_hom :
    baseChangeSplitTorusIso.hom.hom.hom = baseChangeSplitTorusBialgEquiv.toBialgHom :=
  (rfl)

/-- **Compatibility of `baseChangeSplitTorusIso` with `complexSplitting` on points** over every
commutative `ℂ`-algebra `R` with compatible `ℝ`-algebra structure: the two split-torus coordinates
of a base-changed point `g` are the two components of `complexSplitting R`. -/
theorem pointsMulEquiv_mapDomain_baseChangeSplitTorusIso {R : Type*} [CommRing R] [Algebra ℝ R]
    [Algebra ℂ R] [IsScalarTower ℝ ℂ R] (g : WithConv (baseChangeComplex →ₐ[ℂ] R)) :
    (SplitTorus.pointsMulEquiv (BialgHom.mapDomain baseChangeSplitTorusIso.hom.hom.hom g) ⟨0⟩,
      SplitTorus.pointsMulEquiv (BialgHom.mapDomain baseChangeSplitTorusIso.hom.hom.hom g) ⟨1⟩) =
      complexSplitting R (baseChangeComplexPointsMulEquiv R g) := by
  apply Prod.ext <;> apply Units.ext
  · rw [SplitTorus.pointsMulEquiv_apply_coe, BialgHom.mapDomain_apply_apply,
      baseChangeSplitTorusIso_hom_hom_hom, BialgEquiv.toBialgHom_eq_coe,
      BialgEquiv.coe_toBialgHom, baseChangeSplitTorusBialgEquiv_single, toAdd_ofAdd,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide),
      ofConv_splittingBialgEquiv_symm_single]
    simp
  · rw [SplitTorus.pointsMulEquiv_apply_coe, BialgHom.mapDomain_apply_apply,
      baseChangeSplitTorusIso_hom_hom_hom, BialgEquiv.toBialgHom_eq_coe,
      BialgEquiv.coe_toBialgHom, baseChangeSplitTorusBialgEquiv_single, toAdd_ofAdd,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same,
      ofConv_splittingBialgEquiv_symm_single]
    simp

/-- **Scheme-level complex splitting of the Deligne torus**:
`baseChangeComplex ≃ₐc[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] ℂ[T;T⁻¹]` as commutative Hopf `ℂ`-algebras, derived from
the canonical splitting `splittingBialgEquiv` via `baseChangeSplitTorusBialgEquiv`. -/
noncomputable def baseChangeComplexBialgEquiv :
    baseChangeComplex ≃ₐc[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] ℂ[T;T⁻¹] :=
  baseChangeSplitTorusBialgEquiv.symm.trans (SplitTorus.rankTwoTensorBialgEquiv.{0} ℂ)

/-- Comparison between `baseChangeComplexBialgEquiv` and the canonical splitting
`splittingBialgEquiv` on standard monomials. -/
@[simp]
theorem baseChangeComplexBialgEquiv_splittingBialgEquiv_symm_single (p q : ℤ) (r : ℂ) :
    baseChangeComplexBialgEquiv
        (splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) r)) =
      LaurentPolynomial.T p ⊗ₜ[ℂ] (LaurentPolynomial.C r * LaurentPolynomial.T q) := by
  have hsingle :
      splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) r) =
        baseChangeSplitTorusBialgEquiv
          (MonoidAlgebra.single (.ofAdd ((Finsupp.uliftFinTwoAddEquiv ℤ).symm (p, q))) r) := by
    rw [baseChangeSplitTorusBialgEquiv_single]
    simp
  rw [baseChangeComplexBialgEquiv, BialgEquiv.trans_apply, hsingle]
  change (SplitTorus.rankTwoTensorBialgEquiv.{0} ℂ)
      (baseChangeSplitTorusBialgEquiv.symm (baseChangeSplitTorusBialgEquiv _)) = _
  rw [BialgEquiv.symm_apply_apply, SplitTorus.rankTwoTensorBialgEquiv_single]
  simp

/-- The forward bialgebra morphism of `baseChangeSplitTorusBialgEquiv` factors through
`SplitTorus.rankTwoTensorBialgEquiv` and `baseChangeComplexBialgEquiv.symm`. -/
theorem baseChangeSplitTorusBialgEquiv_toBialgHom :
    baseChangeSplitTorusBialgEquiv.toBialgHom =
      baseChangeComplexBialgEquiv.symm.toBialgHom.comp
        (SplitTorus.rankTwoTensorBialgEquiv.{0} ℂ).toBialgHom :=
  BialgHom.ext fun x ↦ by
    rw [baseChangeComplexBialgEquiv, BialgHom.comp_apply, BialgEquiv.toBialgHom_eq_coe,
      BialgEquiv.coe_toBialgHom, BialgEquiv.toBialgHom_eq_coe, BialgEquiv.coe_toBialgHom,
      BialgEquiv.toBialgHom_eq_coe, BialgEquiv.coe_toBialgHom]
    change baseChangeSplitTorusBialgEquiv x =
      baseChangeSplitTorusBialgEquiv.symm.symm
        ((SplitTorus.rankTwoTensorBialgEquiv.{0} ℂ).symm
          (SplitTorus.rankTwoTensorBialgEquiv.{0} ℂ x))
    rw [BialgEquiv.symm_apply_apply]
    rfl

/-- **Compatibility of `baseChangeComplexBialgEquiv` with `complexSplitting` on points** over every
commutative `ℂ`-algebra `R` with compatible `ℝ`-algebra structure. -/
@[simp↓]
theorem mapDomain_baseChangeComplexBialgEquiv {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℂ R]
    [IsScalarTower ℝ ℂ R]
    (p : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] R) × WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] R)) :
    BialgHom.mapDomain baseChangeComplexBialgEquiv.toBialgHom
        (AffineGroup.Product.pointsMulEquiv.symm p) =
      (baseChangeComplexPointsMulEquiv R).symm
        ((complexSplitting R).symm
          (MultiplicativeGroup.pointsMulEquiv p.1, MultiplicativeGroup.pointsMulEquiv p.2)) := by
  have hfactor :
      baseChangeComplexBialgEquiv.toBialgHom =
        (SplitTorus.rankTwoTensorBialgEquiv.{0} ℂ).toBialgHom.comp
          baseChangeSplitTorusBialgEquiv.symm.toBialgHom := by
    rw [baseChangeComplexBialgEquiv, BialgEquiv.toBialgHom_eq_coe, BialgEquiv.trans_toBialgHom]
    rfl
  rw [hfactor, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  set q := BialgHom.mapDomain baseChangeSplitTorusBialgEquiv.symm.toBialgHom
    (BialgHom.mapDomain (SplitTorus.rankTwoTensorBialgEquiv.{0} ℂ).toBialgHom
      (AffineGroup.Product.pointsMulEquiv.symm p))
  apply (baseChangeComplexPointsMulEquiv R).injective
  apply (complexSplitting R).injective
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hq : BialgHom.mapDomain baseChangeSplitTorusIso.hom.hom.hom q =
      BialgHom.mapDomain (SplitTorus.rankTwoTensorBialgEquiv.{0} ℂ).toBialgHom
        (AffineGroup.Product.pointsMulEquiv.symm p) := by
    dsimp only [q]
    rw [baseChangeSplitTorusIso_hom_hom_hom, BialgEquiv.toBialgHom_eq_coe,
      ← BialgEquiv.mapDomainMulEquiv_apply, BialgEquiv.toBialgHom_eq_coe,
      ← BialgEquiv.mapDomainMulEquiv_symm_apply]
    exact (BialgEquiv.mapDomainMulEquiv (A := R) baseChangeSplitTorusBialgEquiv).apply_symm_apply _
  rw [← pointsMulEquiv_mapDomain_baseChangeSplitTorusIso q, hq,
    SplitTorus.pointsMulEquiv_mapDomain_rankTwoTensorBialgEquiv]

/-- **Compatibility of `baseChangeComplexBialgEquiv.symm` with `complexSplitting` on points** over
every commutative `ℂ`-algebra `R` with compatible `ℝ`-algebra structure. -/
@[simp↓]
theorem mapDomain_baseChangeComplexBialgEquiv_symm {R : Type*} [CommRing R] [Algebra ℝ R]
    [Algebra ℂ R] [IsScalarTower ℝ ℂ R] (g : WithConv (baseChangeComplex →ₐ[ℂ] R)) :
    BialgHom.mapDomain baseChangeComplexBialgEquiv.symm.toBialgHom g =
      AffineGroup.Product.pointsMulEquiv.symm
        ((MultiplicativeGroup.pointsMulEquiv (R := ℂ) (A := R)).symm
            (complexSplitting R (baseChangeComplexPointsMulEquiv R g)).1,
          (MultiplicativeGroup.pointsMulEquiv (R := ℂ) (A := R)).symm
            (complexSplitting R (baseChangeComplexPointsMulEquiv R g)).2) := by
  have hg :
      BialgEquiv.mapDomainMulEquiv (A := R) baseChangeComplexBialgEquiv
        (AffineGroup.Product.pointsMulEquiv.symm
          ((MultiplicativeGroup.pointsMulEquiv (R := ℂ) (A := R)).symm
              (complexSplitting R (baseChangeComplexPointsMulEquiv R g)).1,
            (MultiplicativeGroup.pointsMulEquiv (R := ℂ) (A := R)).symm
              (complexSplitting R (baseChangeComplexPointsMulEquiv R g)).2)) = g := by
    rw [BialgEquiv.mapDomainMulEquiv_apply, ← BialgEquiv.toBialgHom_eq_coe,
      mapDomain_baseChangeComplexBialgEquiv]
    simp
  rw [BialgEquiv.toBialgHom_eq_coe, ← BialgEquiv.mapDomainMulEquiv_symm_apply,
    MulEquiv.symm_apply_eq]
  exact hg.symm

end SchemeSplitting

/-! ### Algebraic torus property and non-splitness over `ℝ` -/

section TorusAndNotSplit

/-- After base change from `ℝ` to `ℂ`, the Deligne torus is a split torus. -/
theorem splitTorusCommHopfAlgProperty_baseChange_complex :
    splitTorusCommHopfAlgProperty ℂ baseChangeComplex :=
  (splitTorusCommHopfAlgProperty_iff ℂ _).mpr ⟨2, ⟨baseChangeSplitTorusIso⟩⟩

/-- **The Deligne torus is an algebraic torus over `ℝ`** (split of rank two over `ℂ`). -/
theorem torusCommHopfAlgProperty_S :
    torusCommHopfAlgProperty ℝ (FiniteTypeCommHopfAlgCat.of ℝ S) :=
  torusCommHopfAlgProperty.of_baseChange ℝ ℂ (FiniteTypeCommHopfAlgCat.of ℝ S)
    splitTorusCommHopfAlgProperty_baseChange_complex

/-- **The real points `S(ℝ) ≃* ℂˣ` contain infinitely many elements of finite order**, witnessed by
the primitive `(k + 1)`-th roots of unity `exp (2πI / (k + 1))`. -/
theorem infinite_isOfFinOrder_realPoints :
    Infinite {f : WithConv (S →ₐ[ℝ] ℝ) // IsOfFinOrder f} := by
  let u (k : ℕ) : ℂˣ :=
    ((Complex.isPrimitiveRoot_exp (k + 1) (Nat.succ_ne_zero k)).isUnit
      (Nat.succ_ne_zero k)).unit
  have hprim (k : ℕ) : IsPrimitiveRoot (u k) (k + 1) :=
    (Complex.isPrimitiveRoot_exp (k + 1) (Nat.succ_ne_zero k)).isUnit_unit
      (Nat.succ_ne_zero k)
  let f : ℂˣ →* WithConv (S →ₐ[ℝ] ℝ) := realPointsMulEquiv.symm.toMonoidHom
  refine Infinite.of_injective
    (fun k : ℕ ↦ ⟨f (u k),
      (Function.Injective.isOfFinOrder_iff (f := f) realPointsMulEquiv.symm.injective).2
        ((hprim k).isOfFinOrder (Nat.succ_ne_zero k))⟩)
    fun k l hkl ↦ ?_
  have hu : u k = u l :=
    realPointsMulEquiv.symm.injective (congrArg Subtype.val hkl)
  exact Nat.succ.inj <| (hprim k).eq_orderOf.trans <| (congrArg orderOf hu).trans
    (hprim l).eq_orderOf.symm

/-- For every index type `σ`, `S(ℝ)` is not multiplicatively isomorphic to `σ → ℝˣ`: the real point
`I ∈ ℂˣ` has order four (`I ^ 4 = 1`, `I ^ 2 ≠ 1`), whereas every element `g : σ → ℝˣ` satisfying
`g ^ 4 = 1` already satisfies `g ^ 2 = 1`. -/
theorem isEmpty_realPoints_mulEquiv_pi (σ : Type*) :
    IsEmpty (WithConv (S →ₐ[ℝ] ℝ) ≃* (σ → ℝˣ)) := by
  refine ⟨fun e ↦ ?_⟩
  let uI : ℂˣ := (Complex.isPrimitiveRoot_I.isUnit (by norm_num)).unit
  let ψ : ℂˣ ≃* (σ → ℝˣ) := realPointsMulEquiv.symm.trans e
  have hprim : IsPrimitiveRoot (ψ uI) 4 :=
    (Complex.isPrimitiveRoot_I.isUnit_unit (by norm_num)).map_of_injective ψ.injective
  have h2 : ψ uI ^ 2 = 1 := funext fun i ↦ Units.ext <| by
    have hi4 : ((ψ uI i : ℝˣ) : ℝ) ^ 4 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Pi.pow_apply, hprim.pow_eq_one, Pi.one_apply, Units.val_one]
    rcases (pow_eq_one_iff_of_ne_zero (by positivity : 4 ≠ 0)).mp hi4 with h1 | ⟨hm1, -⟩
    · simp [h1]
    · simp [hm1]
  exact absurd (hprim.dvd_of_pow_eq_one 2 h2) (by norm_num)

/-- **Non-example: the Deligne torus is not split over `ℝ`**, because `S(ℝ) ≃* ℂˣ` is not
multiplicatively isomorphic to `(ℝˣ)ⁿ` (`isEmpty_realPoints_mulEquiv_pi`). -/
theorem not_splitTorusCommHopfAlgProperty_S :
    ¬ splitTorusCommHopfAlgProperty ℝ (FiniteTypeCommHopfAlgCat.of ℝ S) := by
  intro h
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff ℝ _).mp h
  let e : MonoidAlgebra ℝ (Multiplicative (ULift.{0} (Fin n) →₀ ℤ)) ≃ₐc[ℝ] S :=
    _root_.CommHopfAlgCat.ofIso
      ((forget₂ (FiniteTypeCommHopfAlgCat.{0, 0} ℝ) (_root_.CommHopfAlgCat.{0} ℝ)).mapIso i)
  exact (isEmpty_realPoints_mulEquiv_pi (ULift.{0} (Fin n))).false
    ((BialgEquiv.mapDomainMulEquiv (A := ℝ) e).trans SplitTorus.pointsMulEquiv)

end TorusAndNotSplit

end TauCeti.DeligneTorus
