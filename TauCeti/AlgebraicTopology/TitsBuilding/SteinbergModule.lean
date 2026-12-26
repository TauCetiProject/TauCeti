/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced
public import TauCeti.AlgebraicTopology.TitsBuilding.Basic
public import TauCeti.LinearAlgebra.Basis.Semilinear
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

/-!
# The Steinberg module of a vector space

Let `V` be a vector space of finite dimension `n ≥ 1` over a division ring `K`. By the theorem of
Solomon and Tits the reduced homology of the Tits building of `V` is concentrated in degree `n - 2`,
and the Steinberg module `St(V; R)` is this homology with coefficients in `R`.

For `n = 1` the building is empty, and its reduced homology is `R` in degree `-1`. The augmented
chain complex `SSet.augmentedChainComplex` has its grading shifted by one, so that the Steinberg
module is its homology in degree `n - 1`, for all `n ≥ 1`. The convention that the Steinberg module
of a line is `R` with the trivial action is thus part of the definition
(`TauCeti.steinbergModule.isoOfRankLeOne`,
`TauCeti.steinbergModule.congr_eq_refl_of_rank_le_one`). For `V = 0` the building is
empty as well; the truncated difference `n - 1` is `0`, and the definition again gives `R`.
If `V` is infinite-dimensional, `finrank K V = 0` and the definition gives the homology in degree
`0`, which is zero because the building is nonempty.

## Main declarations

* `TauCeti.exactAt_augmentedChainComplex_titsBuilding`: the Solomon–Tits theorem in reduced
  homology.
* `TauCeti.steinbergModule`: the Steinberg module of `V` with coefficients in an object `R`.
* `TauCeti.steinbergModule.congr`: the isomorphism given by a semilinear equivalence.
* `TauCeti.steinbergModule.coefficientMap`: the map induced by a morphism of coefficients, which is
  additive in the morphism.
* `TauCeti.steinbergModule.autHom`: the action of the linear automorphisms of `V`.
* `TauCeti.steinbergModule.representation`: the action as a representation, for coefficients in a
  module over a ring.
* `TauCeti.steinbergModule.isoOfRankLeOne`: the Steinberg module of a line is the coefficient
  object.
* `TauCeti.steinbergModule.toHomology`: in dimension `n + 2`, the Steinberg module is the kernel of
  the map from the homology of the building in degree `n` to that of a point.

## References

* D. Quillen, *Finite generation of the groups Kᵢ of rings of algebraic integers*, Lecture Notes in
  Math. 341 (1973), 179–198, Section 2.
* A. Putman, D. Studenmund, *The dualizing module and top-dimensional cohomology group of
  `GLₙ(𝒪)`*, Math. Z. 300 (2022), 1–31, Section 1.
* L. Solomon, *The Steinberg character of a finite group with BN-pair*, Theory of Finite Groups
  (Harvard, 1968), 213–221.
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe v v' u' w

namespace TauCeti

section SolomonTits

variable (K : Type*) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
  {A : Type u'} [Category.{v'} A] [HasCoproducts.{v} A] [Abelian A] [AB4OfSize.{v} A] (R : A)

/-- **The Solomon–Tits theorem** for reduced homology: the augmented chain complex of the Tits
building of `V` is exact outside degree `finrank K V - 1`, where the subtraction is truncated at
zero. For `V` of finite dimension `n ≥ 1` this says that the reduced homology of the building
vanishes outside degree `n - 2`. If `V` is zero or infinite-dimensional, then `finrank K V = 0` and
the reduced homology vanishes outside degree `-1`. -/
theorem exactAt_augmentedChainComplex_titsBuilding {k : ℕ} (hk : k ≠ finrank K V - 1) :
    ((titsBuilding K V).augmentedChainComplex R).ExactAt k := by
  by_cases h : 1 < Module.rank K V
  · have := titsBuilding.nonempty_iff.2 h
    obtain _ | n := k
    · exact SSet.augmentedChainComplex_exactAt_zero _ R
    rw [SSet.augmentedChainComplex_exactAt_succ_iff]
    by_cases hn : n = finrank K V - 2
    · -- The remaining case is `n = 0` with `V` infinite-dimensional.
      have hfin : ¬ Module.Finite K V := fun _ ↦ by
        rw [← finrank_eq_rank, Nat.one_lt_cast] at h
        lia
      have hinf : Cardinal.aleph0 ≤ Module.rank K V := not_lt.1 (mt rank_lt_aleph0_iff.1 hfin)
      obtain rfl : n = 0 := by rw [hn, finrank_of_not_finite hfin]
      have := titsBuilding.isConnected ((Cardinal.natCast_lt_aleph0 (n := 2)).trans_le hinf)
      exact mono_of_mono_fac (SSet.homologyMap_homology₀ε R (terminal.from (titsBuilding K V)))
    · have := solomonTits K V R hn
      infer_instance
  · have : (titsBuilding K V).HasDimensionLT 0 :=
      (SSet.notNonempty_iff_hasDimensionLT_zero _).1 (mt titsBuilding.nonempty_iff.1 h)
    obtain _ | n := k
    · have := finrank_le_of_rank_le (n := 1) (by simpa using h)
      lia
    · rw [SSet.augmentedChainComplex_exactAt_succ_iff]
      exact ⟨fun _ _ _ ↦ (SSet.isZero_homology_of_hasDimensionLT _ R n 0).eq_of_tgt _ _⟩

end SolomonTits

variable (K : Type*) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
  {A : Type u'} [Category.{v'} A] [HasCoproducts.{v} A] [Preadditive A] [CategoryWithHomology A]
  (R : A)

/-- The Steinberg module of a vector space `V` over a division ring `K` with coefficients in `R`:
the homology of the augmented chain complex of the Tits building of `V` in degree `finrank K V - 1`,
where the subtraction is truncated at zero. For `V` of finite dimension `n ≥ 1` this is the reduced
homology of the building in degree `n - 2`, because the grading of the augmented complex is shifted
by one. -/
def steinbergModule : A :=
  ((titsBuilding K V).augmentedChainComplex R).homology (finrank K V - 1)

namespace steinbergModule

variable {K V}

/-- The Steinberg module as the homology of the augmented chain complex of the Tits building in a
degree `n` that is only propositionally equal to `finrank K V - 1`. -/
def homologyIso {n : ℕ} (h : finrank K V - 1 = n) :
    steinbergModule K V R ≅ ((titsBuilding K V).augmentedChainComplex R).homology n :=
  eqToIso (congrArg (fun m ↦ ((titsBuilding K V).augmentedChainComplex R).homology m) h)

section CoefficientMap

variable {R} {R' R'' : A}

variable (K V) in
/-- The map of Steinberg modules induced by a morphism of coefficients `φ : R ⟶ R'`. -/
def coefficientMap (φ : R ⟶ R') : steinbergModule K V R ⟶ steinbergModule K V R' :=
  (homologyIso R rfl).hom ≫ HomologicalComplex.homologyMap
    (((SSet.augmentedChainComplexFunctor A).map φ).app (titsBuilding K V)) _ ≫
      (homologyIso R' rfl).inv

/-- The change of coefficients on the Steinberg module is the one on the homology of the augmented
chain complex. -/
@[reassoc (attr := simp)]
lemma coefficientMap_homologyIso_hom (φ : R ⟶ R') {n : ℕ} (h : finrank K V - 1 = n) :
    coefficientMap K V φ ≫ (homologyIso R' h).hom =
      (homologyIso R h).hom ≫ HomologicalComplex.homologyMap
        (((SSet.augmentedChainComplexFunctor A).map φ).app (titsBuilding K V)) n := by
  subst h
  simp [coefficientMap]

/-- The identity of the coefficients induces the identity of the Steinberg module. -/
@[simp]
lemma coefficientMap_id : coefficientMap K V (𝟙 R) = 𝟙 (steinbergModule K V R) := by
  rw [← cancel_mono (homologyIso R rfl).hom, coefficientMap_homologyIso_hom]
  simp

/-- The maps of Steinberg modules compose like the morphisms of coefficients. -/
@[reassoc]
lemma coefficientMap_comp (φ : R ⟶ R') (φ' : R' ⟶ R'') :
    coefficientMap K V (φ ≫ φ') = coefficientMap K V φ ≫ coefficientMap K V φ' := by
  rw [← cancel_mono (homologyIso R'' rfl).hom, coefficientMap_homologyIso_hom]
  simp [HomologicalComplex.homologyMap_comp]

/-- The map of Steinberg modules is additive in the morphism of coefficients. -/
@[simp]
lemma coefficientMap_add (φ ψ : R ⟶ R') :
    coefficientMap K V (φ + ψ) = coefficientMap K V φ + coefficientMap K V ψ := by
  rw [← cancel_mono (homologyIso R' rfl).hom, coefficientMap_homologyIso_hom]
  simp [HomologicalComplex.homologyMap_add]

/-- The zero morphism of coefficients induces the zero map of Steinberg modules. -/
@[simp]
lemma coefficientMap_zero : coefficientMap K V (0 : R ⟶ R') = 0 := by
  rw [← cancel_mono (homologyIso R' rfl).hom, coefficientMap_homologyIso_hom]
  simp

/-- An integer multiple of a morphism of coefficients induces the same multiple of the map of
Steinberg modules. -/
@[simp]
lemma coefficientMap_zsmul (m : ℤ) (φ : R ⟶ R') :
    coefficientMap K V (m • φ) = m • coefficientMap K V φ := by
  rw [← cancel_mono (homologyIso R' rfl).hom, coefficientMap_homologyIso_hom, Functor.map_zsmul,
    NatTrans.app_zsmul, ← HomologicalComplex.homologyFunctor_map, Functor.map_zsmul]
  simp

end CoefficientMap

section Congr

variable {K L M : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing M]
  {V W X : Type v} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  [AddCommGroup X] [Module M X]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {τ : L →+* M} {τ' : M →+* L} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
  {ρ : K →+* M} {ρ' : M →+* K} [RingHomInvPair ρ ρ'] [RingHomInvPair ρ' ρ]
  [RingHomCompTriple σ τ ρ] [RingHomCompTriple τ' σ' ρ']

/-- A semilinear equivalence induces an isomorphism of Steinberg modules. -/
def congr (e : V ≃ₛₗ[σ] W) : steinbergModule K V R ≅ steinbergModule L W R :=
  homologyIso R rfl ≪≫ HomologicalComplex.homologyMapIso
    (((SSet.augmentedChainComplexFunctor A).obj R).mapIso (titsBuilding.congr e)) _ ≪≫
      (homologyIso R (by rw [e.finrank_eqₛₗ])).symm

@[reassoc (attr := simp)]
lemma congr_hom_homologyIso_hom (e : V ≃ₛₗ[σ] W) {n : ℕ} (h : finrank L W - 1 = n) :
    (congr R e).hom ≫ (homologyIso R h).hom =
      (homologyIso R (by rwa [e.finrank_eqₛₗ])).hom ≫
        HomologicalComplex.homologyMap
          (SSet.augmentedChainComplexMap (titsBuilding.congr e).hom R) n := by
  obtain rfl : finrank K V - 1 = n := by rwa [e.finrank_eqₛₗ]
  simp [congr]

@[simp]
lemma congr_refl : congr R (LinearEquiv.refl K V) = .refl (steinbergModule K V R) := by
  ext
  rw [← cancel_mono (homologyIso R rfl).hom, congr_hom_homologyIso_hom]
  simp

@[simp]
lemma congr_trans (e : V ≃ₛₗ[σ] W) (e' : W ≃ₛₗ[τ] X) :
    congr R (e.trans e' : V ≃ₛₗ[ρ] X) = congr R e ≪≫ congr R e' := by
  ext
  rw [← cancel_mono (homologyIso R rfl).hom, congr_hom_homologyIso_hom]
  simp [HomologicalComplex.homologyMap_comp]

@[simp]
lemma congr_symm (e : V ≃ₛₗ[σ] W) : (congr R e).symm = congr R e.symm := by
  have h : congr R e ≪≫ congr R e.symm = .refl _ := by
    rw [← congr_trans (ρ := .id K) (ρ' := .id K), LinearEquiv.self_trans_symm, congr_refl]
  exact Iso.ext (Iso.inv_ext (by rw [← Iso.trans_hom, h, Iso.refl_hom]))

/-- The isomorphism given by a semilinear equivalence commutes with changes of coefficients. -/
@[reassoc]
lemma congr_hom_coefficientMap (e : V ≃ₛₗ[σ] W) {R R' : A} (φ : R ⟶ R') :
    (congr R e).hom ≫ coefficientMap L W φ = coefficientMap K V φ ≫ (congr R' e).hom := by
  rw [← cancel_mono (homologyIso R' rfl).hom]
  simp [← HomologicalComplex.homologyMap_comp]

/-- The action of the linear automorphisms of `V` on its Steinberg module. -/
def autHom : (V ≃ₗ[K] V) →* Aut (steinbergModule K V R) where
  toFun e := .of (congr R e)
  map_one' := Aut.ext <| by rw [LinearEquiv.one_eq_refl, congr_refl, Aut.one_asIso]
  map_mul' e e' := Aut.ext <| by
    rw [LinearEquiv.mul_eq_trans, congr_trans, Aut.mul_asIso]

@[simp]
lemma autHom_apply_asIso (e : V ≃ₗ[K] V) : (autHom R e).asIso = congr R e := (rfl)

section RankLeOne

/-- The Steinberg module of a line is the coefficient object: the Tits building of a space of
dimension at most one is empty, and its reduced homology is `R` in degree `-1`. -/
def isoOfRankLeOne (h : Module.rank K V ≤ 1) : R ≅ steinbergModule K V R :=
  have := (titsBuilding K V).isIso_augmentedHomologyZeroπ
    (mt titsBuilding.nonempty_iff.1 h.not_gt) R
  asIso ((titsBuilding K V).augmentedHomologyZeroπ R) ≪≫
    (homologyIso R (Nat.sub_eq_zero_of_le (finrank_le_of_rank_le (by simpa using h)))).symm

@[reassoc (attr := simp)]
lemma isoOfRankLeOne_hom_homologyIso_hom (h : Module.rank K V ≤ 1)
    (h' : finrank K V - 1 = 0) :
    (isoOfRankLeOne R h).hom ≫ (homologyIso R h').hom =
      (titsBuilding K V).augmentedHomologyZeroπ R := by
  simp [isoOfRankLeOne]

/-- The identification of the Steinberg module of a line with the coefficient object is compatible
with semilinear equivalences. -/
@[reassoc (attr := simp)]
lemma isoOfRankLeOne_hom_congr_hom (h : Module.rank K V ≤ 1) (e : V ≃ₛₗ[σ] W) :
    (isoOfRankLeOne R h).hom ≫ (congr R e).hom =
      (isoOfRankLeOne R (e.rank_eqₛₗ.symm.trans_le h)).hom := by
  have h' := e.rank_eqₛₗ.symm.trans_le h
  have hW : finrank L W - 1 = 0 := Nat.sub_eq_zero_of_le (finrank_le_of_rank_le (by simpa using h'))
  rw [← cancel_mono (homologyIso R hW).hom]
  simp [SSet.augmentedHomologyZeroπ_naturality]

/-- The identification of the Steinberg module of a line with the coefficient object is natural in
the coefficients. -/
@[reassoc (attr := simp)]
lemma isoOfRankLeOne_hom_coefficientMap (h : Module.rank K V ≤ 1) {R R' : A} (φ : R ⟶ R') :
    (isoOfRankLeOne R h).hom ≫ coefficientMap K V φ = φ ≫ (isoOfRankLeOne R' h).hom := by
  have hV : finrank K V - 1 = 0 := Nat.sub_eq_zero_of_le (finrank_le_of_rank_le (by simpa using h))
  rw [← cancel_mono (homologyIso R' hV).hom]
  simp

/-- The semilinear automorphisms of a line act trivially on its Steinberg module. -/
lemma congr_eq_refl_of_rank_le_one {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (h : Module.rank K V ≤ 1) (e : V ≃ₛₗ[σ] V) :
    congr R e = .refl _ := by
  ext
  rw [← cancel_epi (isoOfRankLeOne R h).hom, isoOfRankLeOne_hom_congr_hom]
  simp

end RankLeOne

section Homology

/-- For `V` of dimension `n + 2`, the canonical map from the Steinberg module of `V` to the homology
of the Tits building of `V` in degree `n`. It is an isomorphism for `n ≠ 0`, and for all `n` it is
the kernel of the map to the homology of a point (`TauCeti.steinbergModule.toHomologyIsKernel`). -/
def toHomology {n : ℕ} (h : finrank K V = n + 2) :
    steinbergModule K V R ⟶ (titsBuilding K V).homology R n :=
  (homologyIso R (by lia)).hom ≫ (titsBuilding K V).augmentedHomologyι R n

/-- The map to the homology of the building, in terms of the identification of the Steinberg module
with the homology of the augmented chain complex. -/
@[reassoc]
lemma toHomology_def {n : ℕ} (h : finrank K V = n + 2) :
    toHomology R h = (homologyIso R (by lia)).hom ≫ (titsBuilding K V).augmentedHomologyι R n :=
  (rfl)

instance {n : ℕ} (h : finrank K V = n + 2) : Mono (toHomology R h) := by
  unfold toHomology
  infer_instance

instance {n : ℕ} (h : finrank K V = n + 1 + 2) : IsIso (toHomology R h) := by
  unfold toHomology
  infer_instance

@[reassoc (attr := simp)]
lemma toHomology_homologyMap_terminal {n : ℕ} (h : finrank K V = n + 2) :
    toHomology R h ≫ SSet.homologyMap (terminal.from (titsBuilding K V)) R n = 0 := by
  simp [toHomology]

/-- For `V` of dimension `n + 2`, the Steinberg module of `V` is the kernel of the map from the
homology of the Tits building of `V` in degree `n` to the homology of a point. -/
def toHomologyIsKernel {n : ℕ} (h : finrank K V = n + 2) :
    IsLimit (KernelFork.ofι (toHomology R h) (toHomology_homologyMap_terminal R h)) :=
  IsLimit.ofIsoLimit ((titsBuilding K V).augmentedHomologyιIsKernel R n)
    (Fork.ext (homologyIso R (by lia)).symm (by simp [toHomology]))

/-- The map from the Steinberg module to the homology of the Tits building is compatible with
semilinear equivalences. -/
@[reassoc]
lemma congr_hom_toHomology (e : V ≃ₛₗ[σ] W) {n : ℕ} (h : finrank L W = n + 2) :
    (congr R e).hom ≫ toHomology R h =
      toHomology R (e.finrank_eqₛₗ.trans h) ≫ SSet.homologyMap (titsBuilding.congr e).hom R n := by
  simp [toHomology, SSet.augmentedHomologyι_naturality]

/-- The map from the Steinberg module to the homology of the Tits building is natural in the
coefficients. -/
@[reassoc]
lemma coefficientMap_toHomology {R R' : A} (φ : R ⟶ R') {n : ℕ} (h : finrank K V = n + 2) :
    coefficientMap K V φ ≫ toHomology R' h =
      toHomology R h ≫ HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor A).map φ).app (titsBuilding K V)) n := by
  simp [toHomology]

end Homology

end Congr

section Representation

variable {K : Type*} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
  {k : Type u'} [Ring k] [HasCoproducts.{v} (ModuleCat.{w} k)] (M : ModuleCat.{w} k)

/-- The Steinberg module of `V` with coefficients in a module `M` over a ring `k`, as a
`k`-linear representation of the group of linear automorphisms of `V`. -/
def representation : Representation k (V ≃ₗ[K] V) (steinbergModule K V M : ModuleCat k) :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp (Aut.toEnd.comp (autHom M))

-- Not a `simp` lemma: it would unfold the representation before
-- `TauCeti.steinbergModule.representation_apartmentClass` applies.
lemma representation_apply (e : V ≃ₗ[K] V) :
    representation M e = (congr M e).hom.hom := (rfl)

/-- The representation of the linear automorphisms of a line on its Steinberg module is trivial. -/
lemma isTrivial_representation (h : Module.rank K V ≤ 1) :
    (representation (K := K) (V := V) M).IsTrivial where
  out e := by simp [representation_apply, congr_eq_refl_of_rank_le_one M h]

end Representation

end steinbergModule

end TauCeti
