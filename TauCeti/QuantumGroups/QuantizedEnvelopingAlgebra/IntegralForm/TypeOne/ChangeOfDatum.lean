/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.RestrictScalars.Basic
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Functoriality
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Category
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.WeightMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Degree
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient.ChangeOfDatum

/-!
# Change of root datum for the categories `Rep_q(G)`

A morphism `φ : D → D'` of Cartan data, with transpose `φ^* : X' → X` on weights, induces a functor
`Rep_q(D') ⥤ Rep_q(D)` by restriction along `U_k(D) → U_k(D')`. A vector of weight `μ` for `D'` has
weight `φ^* μ` for `D`. If `φ^*` is injective, then the functor is fully faithful. This holds for
every Cartan datum, not only in finite type, over every field `k` and for every `q ∈ kˣ`.

For example, if `G → G'` is a central isogeny of semisimple groups, then `X' ⊆ X` have the same
roots, and `Rep_q(G')` is a full subcategory of `Rep_q(G)`.

For the proof of fullness, let `f` be a `U_k(D)`-linear map between type-1 modules over `U_k(D')`.
It preserves the weights for `D`, hence those for `D'` if `φ^*` is injective, so it commutes with
the toral elements of `U_k(D')`. It commutes with the divided powers `Eᵢ^(r)` and `Fᵢ^(r)`, since
these are the images of those of `U_k(D)`.

The restriction of a simple type-1 module is simple, also if `φ^*` is not injective: the weights of
a simple type-1 module lie in one coset of the root lattice, and `φ^*` is injective on each coset.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.changeOfDatum`: the functor.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.changeOfDatumEquiv`: the `k`-linear
  identification of the restriction of `M` with `M`.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.changeOfDatumFullyFaithful`: the functor is
  fully faithful if `φ^*` is injective.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.comap_coarsenGrading`: the weight laws for
  the restriction of a module.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.isSimpleModule_iff_of_specializedFormMap`: a type-1
  module over `U_k(D')` is simple if and only if its restriction to `U_k(D)` is simple.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.mem_grading_changeOfDatum`: the weight
  grading of the restriction of `M`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §2.2 and §31.1.
-/

public section

open CategoryTheory LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section Module

variable {ι X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  [DecidableEq ι] {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

variable [Module (IntegralFormBaseChange D' k) M] [IsScalarTower k (IntegralFormBaseChange D' k) M]
  [Module (IntegralFormBaseChange D k) N] [IsScalarTower k (IntegralFormBaseChange D k) N]

/-- **The weight laws under a morphism of Cartan data.** Let `M` be a module over `U_k(D')` and `N`
a module over `U_k(D)` that embeds in the restriction of `M`. If a family `M_μ` satisfies the weight
laws for `D'`, then the preimages in `N` of the sums of the `M_ν` with `φ^* ν = μ` satisfy the
weight laws for `D`. -/
theorem SatisfiesWeightLaws.comap_coarsenGrading (φ : CartanDatum.Hom D D') {w : X' → Submodule k M}
    (h : SatisfiesWeightLaws D' M w) (e : N →ₗ[k] M) (he : Function.Injective e)
    (hφ : ∀ (x : IntegralFormBaseChange D k) (n : N), e (x • n) = specializedFormMap k φ x • e n) :
    SatisfiesWeightLaws D N fun μ => (coarsenGrading w φ.weightMap μ).comap e := by
  -- An element that acts on each `M_ν` with `φ^* ν = μ` by one scalar acts by it on their sum.
  have scalar {μ : X} (x : IntegralFormBaseChange D k) (a : k)
      (hx : ∀ ν, φ.weightMap ν = μ → ∀ m ∈ w ν, specializedFormMap k φ x • m = a • m) {n : N}
      (hn : e n ∈ coarsenGrading w φ.weightMap μ) : x • n = a • n := by
    refine he ?_
    rw [hφ, map_smul]
    exact coarsenGrading_induction (motive := fun m => specializedFormMap k φ x • m = a • m) hn hx
      (by rw [smul_zero, smul_zero]) fun m m' hm hm' => by rw [smul_add, smul_add, hm, hm']
  have shift {μ μ' : X} (x : IntegralFormBaseChange D k) (β : X') (hμ' : μ' = μ + φ.weightMap β)
      (hx : ∀ ν, ∀ m ∈ w ν, specializedFormMap k φ x • m ∈ w (ν + β)) {n : N}
      (hn : e n ∈ coarsenGrading w φ.weightMap μ) :
      e (x • n) ∈ coarsenGrading w φ.weightMap μ' := by
    rw [hφ, hμ']
    exact smul_mem_coarsenGrading hx φ.weightMap hn
  constructor
  · refine fun hm y => scalar _ _ (fun ν hν m hm => ?_) hm
    rw [specializedFormMap_specializedK, h.k_smul hm, ← hν, φ.pairing_weightMap]
  · refine fun hm y c n => scalar _ _ (fun ν hν m hm => ?_) hm
    rw [specializedFormMap_specializedToralBinomial, h.toralBinomial_smul hm, ← hν,
      φ.pairing_weightMap]
  · refine fun hm i n => scalar _ _ (fun ν hν m hm => ?_) hm
    rw [specializedFormMap_specializedSimpleToralBinomial, h.simpleToralBinomial_smul hm, ← hν,
      φ.pairing_weightMap, φ.map_coroot, φ.symmetrizer_eq]
  · refine fun hm i r => shift _ (r • D'.root i) (by simp) (fun ν m hm => ?_) hm
    rw [specializedFormMap_specializedDividedE]
    exact h.dividedE_smul_mem hm i r
  · refine fun hm i r => shift _ (-(r • D'.root i)) (by simp [sub_eq_add_neg])
      (fun ν m hm => ?_) hm
    rw [specializedFormMap_specializedDividedF, ← sub_eq_add_neg]
    exact h.dividedF_smul_mem hm i r

/-- **The restriction of a type-1 module along a morphism of Cartan data satisfies the weight
laws**, for the grading in which a vector of weight `μ` for `D'` has weight `φ^* μ` for `D`. The
hypothesis says that `e` identifies `N` with the restriction of `M`. -/
theorem SatisfiesWeightLaws.map_coarsen [DecidableEq X] [DecidableEq X']
    (φ : CartanDatum.Hom D D') {G : InternalGrading k M X'} (h : SatisfiesWeightLaws D' M G.piece)
    (e : N ≃ₗ[k] M)
    (hφ : ∀ (x : IntegralFormBaseChange D k) (n : N), e (x • n) = specializedFormMap k φ x • e n) :
    SatisfiesWeightLaws D N ((G.coarsen φ.weightMap).map e.symm).piece := by
  convert h.comap_coarsenGrading φ e.toLinearMap e.injective hφ using 1
  ext μ n
  rw [InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm, InternalGrading.coarsen_piece,
    Submodule.mem_comap, LinearEquiv.coe_toLinearMap]

/-- **A type-1 module over `U_k(D')` is simple if and only if its restriction to `U_k(D)` is
simple**, for every morphism `φ : D → D'` of Cartan data. The module need not be finite-dimensional.
The hypothesis `hφ` says that `e` identifies `N` with the restriction of `M`. -/
theorem IsTypeOne.isSimpleModule_iff_of_specializedFormMap [DecidableEq X']
    (hM : IsTypeOne D' k M) (φ : CartanDatum.Hom D D') (e : N ≃ₗ[k] M)
    (hφ : ∀ (x : IntegralFormBaseChange D k) (n : N), e (x • n) = specializedFormMap k φ x • e n) :
    IsSimpleModule (IntegralFormBaseChange D k) N ↔
      IsSimpleModule (IntegralFormBaseChange D' k) M := by
  constructor <;> intro h
  · have := IsSimpleModule.nontrivial (IntegralFormBaseChange D k) N
    have := e.symm.toEquiv.nontrivial
    refine (isSimpleModule_iff _ _).mpr ⟨fun P => ?_⟩
    -- The preimage `P'` of `P` in `N` is a submodule. By definition, `n ∈ P'` means `e n ∈ P`.
    let P' : Submodule (IntegralFormBaseChange D k) N :=
      { (P.restrictScalars k).comap e.toLinearMap with
        smul_mem' := fun x n hn => by
          change e (x • n) ∈ P
          exact hφ x n ▸ P.smul_mem _ hn }
    have hP' (m : M) : e.symm m ∈ P' ↔ m ∈ P := by
      change e (e.symm m) ∈ P ↔ m ∈ P
      rw [LinearEquiv.apply_symm_apply]
    refine (eq_bot_or_eq_top P').imp (fun h => ?_) fun h => ?_
    · refine (Submodule.eq_bot_iff _).mpr fun m hm => ?_
      simpa [h] using (hP' m).mpr hm
    · exact (Submodule.eq_top_iff').mpr fun m => (hP' m).mp (h ▸ Submodule.mem_top)
  · have := IsSimpleModule.nontrivial (IntegralFormBaseChange D' k) M
    have := e.toEquiv.nontrivial
    refine (isSimpleModule_iff _ _).mpr ⟨fun P => ?_⟩
    obtain ⟨G, hG⟩ := isTypeOne_iff.mp hM
    obtain ⟨c, hc⟩ := exists_forall_eq_of_isSimpleModule (R := k) (M := M) D'.rootCoset_root
    -- The image `P'` of `P` in `M` is the kernel of `M ≃ N → N ⧸ P`, so it is stable under
    -- `U_k(D')`. By definition, `m ∈ P'` means `π m = 0`.
    let π : M →ₗ[k] N ⧸ P := P.mkQ.restrictScalars k ∘ₗ e.symm.toLinearMap
    have hπ (x : IntegralFormBaseChange D k) (m : M) :
        π (specializedFormMap k φ x • m) = x • π m := by
      have hx : e.symm (specializedFormMap k φ x • m) = x • e.symm m := by
        rw [LinearEquiv.symm_apply_eq, hφ, LinearEquiv.apply_symm_apply]
      simp [π, hx]
    let P' : Submodule (IntegralFormBaseChange D' k) M :=
      { LinearMap.ker π with
        smul_mem' := fun x m hm => map_smul_eq_zero_of_injOn_weightMap
          (isWeightGrading_iff_satisfiesWeightLaws.mpr hG)
          ((φ.injOn_weightMap_rootCoset c).mono fun μ hμ =>
            hc μ (by rwa [← hG.piece_eq_toralWeightSpace])) hπ x hm }
    have hP' (n : N) : e n ∈ P' ↔ n ∈ P := by
      change π (e n) = 0 ↔ n ∈ P
      simp [π]
    refine (eq_bot_or_eq_top P').imp (fun h => ?_) fun h => ?_
    · refine (Submodule.eq_bot_iff _).mpr fun n hn => ?_
      simpa [h] using (hP' n).mpr hn
    · exact (Submodule.eq_top_iff').mpr fun n => (hP' n).mp (h ▸ Submodule.mem_top)

end Module

/-! ### The functor -/

noncomputable section Category

universe u v w w'

variable {ι : Type v} {X Y : Type w} {X' Y' : Type w'} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] [DecidableEq ι] [DecidableEq X] [DecidableEq X']
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]
  (φ : CartanDatum.Hom D D')

namespace TypeOneModuleCat

open FiniteHopfModuleCat

/-- The restriction of a type-1 module along `U_k(D) → U_k(D')` is type-1. -/
theorem isTypeOne_restrictScalars (M : TypeOneModuleCat D' k) :
    isTypeOne D k ((restrictScalars (specializedFormMap k φ)).obj M.obj) :=
  (M.satisfiesWeightLaws_grading.map_coarsen φ (restrictScalarsEquiv _ M.obj)
    (restrictScalarsEquiv_smul _ M.obj)).isTypeOne

/-- **Change of root datum**: the functor `Rep_q(D') ⥤ Rep_q(D)` of restriction along the map
`U_k(D) → U_k(D')` of a morphism `φ : D → D'` of Cartan data. -/
def changeOfDatum : TypeOneModuleCat D' k ⥤ TypeOneModuleCat D k :=
  (isTypeOne D k).lift ((isTypeOne D' k).ι ⋙ restrictScalars (specializedFormMap k φ))
    (isTypeOne_restrictScalars k φ)

/-- Change of root datum is restriction of scalars on the underlying `U_k(D')`-modules. -/
def changeOfDatumCompιIso : changeOfDatum k φ ⋙ (isTypeOne D k).ι ≅
    (isTypeOne D' k).ι ⋙ restrictScalars (specializedFormMap k φ) :=
  (isTypeOne D k).liftCompιIso _ _

/-- The `k`-linear identification of the restriction of `M` with `M`. -/
def changeOfDatumEquiv (M : TypeOneModuleCat D' k) :
    ((changeOfDatum k φ).obj M).obj ≃ₗ[k] M.obj :=
  restrictScalarsEquiv (specializedFormMap k φ) M.obj

/-- An element `x` of `U_k(D)` acts on the restriction of `M` as its image in `U_k(D')`. -/
@[simp]
theorem changeOfDatumEquiv_smul (M : TypeOneModuleCat D' k) (x : IntegralFormBaseChange D k)
    (m : ((changeOfDatum k φ).obj M).obj) :
    changeOfDatumEquiv k φ M (x • m) = specializedFormMap k φ x • changeOfDatumEquiv k φ M m :=
  restrictScalarsEquiv_smul _ _ _ _

/-- The inverse identification carries the action of the image of `x ∈ U_k(D)` in `U_k(D')` to the
action of `x`. -/
@[simp]
theorem changeOfDatumEquiv_symm_smul (M : TypeOneModuleCat D' k) (x : IntegralFormBaseChange D k)
    (m : M.obj) : (changeOfDatumEquiv k φ M).symm (specializedFormMap k φ x • m) =
      x • (changeOfDatumEquiv k φ M).symm m := by
  rw [LinearEquiv.symm_apply_eq, changeOfDatumEquiv_smul, LinearEquiv.apply_symm_apply]

/-- Change of root datum keeps the underlying function of a morphism. -/
@[simp]
theorem changeOfDatumEquiv_map {M N : TypeOneModuleCat D' k} (f : M ⟶ N)
    (m : ((changeOfDatum k φ).obj M).obj) :
    changeOfDatumEquiv k φ N (((changeOfDatum k φ).map f).hom.hom.hom m) =
      f.hom.hom.hom (changeOfDatumEquiv k φ M m) :=
  restrictScalarsEquiv_map _ f.hom m

/-- The inverse identifications carry a morphism to its image under change of root datum. -/
@[simp]
theorem changeOfDatumEquiv_symm_map {M N : TypeOneModuleCat D' k} (f : M ⟶ N) (m : M.obj) :
    (changeOfDatumEquiv k φ N).symm (f.hom.hom.hom m) =
      ((changeOfDatum k φ).map f).hom.hom.hom ((changeOfDatumEquiv k φ M).symm m) := by
  rw [LinearEquiv.symm_apply_eq, changeOfDatumEquiv_map, LinearEquiv.apply_symm_apply]

/-- The components of `changeOfDatumCompιIso` are the identity on the underlying vector spaces. -/
@[simp]
theorem restrictScalarsEquiv_changeOfDatumCompιIso_hom_app (M : TypeOneModuleCat D' k)
    (m : ((changeOfDatum k φ).obj M).obj) :
    restrictScalarsEquiv (specializedFormMap k φ) M.obj
        (ModuleCat.Hom.hom (A := ((changeOfDatum k φ).obj M).obj.obj)
          (B := ((restrictScalars (specializedFormMap k φ)).obj M.obj).obj)
          ((changeOfDatumCompιIso k φ).hom.app M).hom m) =
      changeOfDatumEquiv k φ M m := (rfl)

/-- The components of the inverse of `changeOfDatumCompιIso` are the identity on the underlying
vector spaces. -/
@[simp]
theorem changeOfDatumEquiv_changeOfDatumCompιIso_inv_app (M : TypeOneModuleCat D' k)
    (m : (restrictScalars (specializedFormMap k φ)).obj M.obj) :
    changeOfDatumEquiv k φ M
        (ModuleCat.Hom.hom (A := ((restrictScalars (specializedFormMap k φ)).obj M.obj).obj)
          (B := ((changeOfDatum k φ).obj M).obj.obj)
          ((changeOfDatumCompιIso k φ).inv.app M).hom m) =
      restrictScalarsEquiv (specializedFormMap k φ) M.obj m := (rfl)

/-- The weight grading of the restriction of `M` is the grading of `M`, with a vector of weight `μ`
given the weight `φ^* μ`. -/
theorem grading_changeOfDatum (M : TypeOneModuleCat D' k) :
    ((changeOfDatum k φ).obj M).grading =
      (M.grading.coarsen φ.weightMap).map (changeOfDatumEquiv k φ M).symm :=
  (eq_grading _ (M.satisfiesWeightLaws_grading.map_coarsen φ (changeOfDatumEquiv k φ M)
    (changeOfDatumEquiv_smul k φ M))).symm

/-- The weight space of weight `μ` of the restriction of `M` is the sum of the weight spaces of `M`
of the weights `ν` with `φ^* ν = μ`. -/
@[simp]
theorem mem_grading_changeOfDatum {M : TypeOneModuleCat D' k} {μ : X}
    {m : ((changeOfDatum k φ).obj M).obj} :
    m ∈ ((changeOfDatum k φ).obj M).grading.piece μ ↔
      changeOfDatumEquiv k φ M m ∈ coarsenGrading M.grading.piece φ.weightMap μ := by
  rw [grading_changeOfDatum, InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm,
    InternalGrading.coarsen_piece]

variable {φ} in
/-- If `φ^*` is injective, then the weight space of weight `φ^* μ` of the restriction of `M` is the
weight space of weight `μ` of `M`. -/
theorem mem_grading_changeOfDatum_weightMap (hφ : Function.Injective φ.weightMap)
    {M : TypeOneModuleCat D' k} {μ : X'} {m : ((changeOfDatum k φ).obj M).obj} :
    m ∈ ((changeOfDatum k φ).obj M).grading.piece (φ.weightMap μ) ↔
      changeOfDatumEquiv k φ M m ∈ M.grading.piece μ := by
  rw [mem_grading_changeOfDatum, coarsenGrading_apply_of_injective _ hφ]

instance : (changeOfDatum k φ).Additive :=
  inferInstanceAs (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ restrictScalars (specializedFormMap k φ)) _).Additive

instance : (changeOfDatum k φ).Linear k :=
  inferInstanceAs ((ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ restrictScalars (specializedFormMap k φ)) _).Linear k)

instance : (changeOfDatum k φ).Faithful :=
  inferInstanceAs (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ restrictScalars (specializedFormMap k φ)) _).Faithful

variable {φ}

/-- **If `φ^*` is injective, then change of root datum is full.** -/
theorem full_changeOfDatum (hφ : Function.Injective φ.weightMap) : (changeOfDatum k φ).Full where
  map_surjective {M N} f := by
    let eM := changeOfDatumEquiv k φ M
    let eN := changeOfDatumEquiv k φ N
    let g : M.obj →ₗ[k] N.obj := eM.arrowCongr eN (f.hom.hom.hom.restrictScalars k)
    have hg (m : ((changeOfDatum k φ).obj M).obj) : g (eM m) = eN (f.hom.hom.hom m) := by
      simp [g]
    -- `g` commutes with the image of `U_k(D)`.
    have hsmul (x : IntegralFormBaseChange D k) (m : M.obj) :
        g (specializedFormMap k φ x • m) = specializedFormMap k φ x • g m := by
      obtain ⟨m, rfl⟩ := eM.surjective m
      rw [← changeOfDatumEquiv_smul, hg, hg, map_smul, changeOfDatumEquiv_smul]
    let F : M.obj →ₗ[IntegralFormBaseChange D' k] N.obj :=
      { g with
        map_smul' := M.satisfiesWeightLaws_grading.map_smul_of_map_mem N.satisfiesWeightLaws_grading
          g (fun μ m hm => by
            obtain ⟨m, rfl⟩ := eM.surjective m
            rw [hg, ← mem_grading_changeOfDatum_weightMap k hφ]
            exact ((changeOfDatum k φ).obj M).satisfiesWeightLaws_grading.map_mem_piece
              ((changeOfDatum k φ).obj N).satisfiesWeightLaws_grading f.hom.hom.hom
                ((mem_grading_changeOfDatum_weightMap k hφ).2 hm))
          (fun i r m => by simpa using hsmul (specializedDividedE D k i r) m)
          (fun i r m => by simpa using hsmul (specializedDividedF D k i r) m) }
    refine ⟨ObjectProperty.homMk (FiniteHopfModuleCat.ofHom F), ?_⟩
    ext m
    refine eN.injective ?_
    rw [changeOfDatumEquiv_map]
    exact hg m

/-- **If `φ^*` is injective, then change of root datum is fully faithful**: `Rep_q(D')` is a full
subcategory of `Rep_q(D)`. -/
def changeOfDatumFullyFaithful (hφ : Function.Injective φ.weightMap) :
    (changeOfDatum k φ).FullyFaithful :=
  have := full_changeOfDatum k hφ
  .ofFullyFaithful _

end TypeOneModuleCat

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
