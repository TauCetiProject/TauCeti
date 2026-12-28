/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Topology
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.GroupTheory.Index.Pi
import TauCeti.GroupTheory.Index.Supremum
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Finiteness of the class number of a torus

Let `T` be a torus over a number field `F`, and let `U` be an open subgroup of the group
`T(𝔸_{F,f})` of finite adelic points. This file proves that the double coset space
`T(F) \ T(𝔸_{F,f}) / U` is finite. For `T = 𝔾ₘ` and `U` the group of everywhere integral units it
is the ideal class group of `F`.

The torus need not be split. Let `L / F` be a finite Galois extension splitting `T`, with group `G`.

* Over `L` the group `T(𝔸_{L,f})` is a finite power of the group of finite ideles of `L`. Let
  `W` be the subgroup of families of everywhere integral units. The finiteness of the class group of
  `L` says that `T(L) W` has finite index, and Dirichlet's unit theorem says that `T(L) ⊓ W` is
  finitely generated.
* The group `W` is `G`-stable, although the splitting need not be `G`-equivariant: `W` contains
  every compact subgroup of `T(𝔸_{L,f})`, and `G` acts by continuous automorphisms.
* It follows from the finiteness of `G` that `T(L)^G W^G` has finite index in `T(𝔸_{L,f})^G`
  (`Subgroup.finiteIndex_comap_sup_comap_of_range_eq_fixedPoints`). By Galois descent for the finite
  adeles, `T(𝔸_{L,f})^G = T(𝔸_{F,f})` and `T(L)^G = T(F)`.
* The map `T(𝔸_{F,f}) → T(𝔸_{L,f})` is a closed embedding, so the preimage of `W` is compact, and an
  open subgroup `U` has finite index in it.

## Main results

* `TauCeti.AdelicPoints.finiteIndex_range_finiteDiagonal_sup`: for a torus `T` and an open subgroup
  `U` of `T(𝔸_{F,f})`, the subgroup `T(F) U` has finite index.
* `TauCeti.AdelicPoints.finite_doubleCosetQuotient_finiteDiagonal`: the double coset space
  `T(F) \ T(𝔸_{F,f}) / U` is finite.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 5.1, p. 19, for all linear algebraic groups.
* T. Ono, *Arithmetic of algebraic tori*, Ann. of Math. 74 (1961), 101–139.
-/

public section

open CategoryTheory IsDedekindDomain NumberField Topology WithConv
open TauCeti.GlobalNumberFields TauCeti.PointTopology
open scoped TensorProduct

universe u

namespace TauCeti.AdelicPoints

noncomputable section

/-! ### Points of a split torus -/

section SplitPoints

variable {F L H σ A B : Type*} [Field F] [Field L] [Algebra F L] [CommRing H] [HopfAlgebra F H]
  [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]
  [CommRing B] [Algebra F B] [Algebra L B] [IsScalarTower F L B]
  (e : MonoidAlgebra L (Multiplicative (σ →₀ ℤ)) ≃ₐc[L] L ⊗[F] H)

variable (A) in
/-- An isomorphism of `G_L` with the split torus `𝔾ₘ^σ` identifies the points of `G` in an
`L`-algebra `A` with the families of units of `A`. -/
private def splitPoints : WithConv (H →ₐ[F] A) ≃* (σ → Aˣ) :=
  (AlgHom.baseChangePointsMulEquiv (K := L)).trans <|
    e.mapDomainMulEquiv.trans SplitTorus.pointsMulEquiv

/-- `splitPoints` is natural in the `L`-algebra. -/
private theorem splitPoints_mapValue (φ : A →ₐ[L] B) (x : WithConv (H →ₐ[F] A)) (i : σ) :
    splitPoints B e (AlgHom.mapValue (φ.restrictScalars F) x) i =
      Units.map (φ : A →* B) (splitPoints A e x i) := by
  simp only [splitPoints, MulEquiv.trans_apply, ← AlgHom.mapValue_baseChangePointsMulEquiv]
  rw [BialgEquiv.mapDomainMulEquiv_apply, BialgHom.mapDomain_mapValue_apply,
    SplitTorus.pointsMulEquiv_mapValue]
  simp

/-- `splitPoints` is a homeomorphism for the point topology and the units topology. -/
private theorem isHomeomorph_splitPoints [TopologicalSpace A] [IsTopologicalSemiring A] :
    IsHomeomorph (splitPoints A e) := by
  convert ((baseChangePointsContinuousMulEquiv (K := L)).trans <|
    e.mapDomainContinuousMulEquiv.trans <|
      SplitTorus.pointsContinuousMulEquiv L σ A).toHomeomorph.isHomeomorph using 1
  ext x : 1
  simp [splitPoints]

end SplitPoints

/-! ### Families of finite ideles -/

section Families

open FiniteAdeleRing

variable (L σ : Type*) [Field L] [NumberField L]

/-- The families of everywhere integral units. -/
private def integralFamilies : Subgroup (σ → (FiniteAdeleRing (𝓞 L) L)ˣ) :=
  .pi .univ fun _ ↦ integralUnits (𝓞 L) L

/-- The families of principal finite ideles. -/
private def principalFamilies : Subgroup (σ → (FiniteAdeleRing (𝓞 L) L)ˣ) :=
  .pi .univ fun _ ↦ (unitEmbedding (𝓞 L) L).range

private theorem isCompact_integralFamilies :
    IsCompact (integralFamilies L σ : Set (σ → (FiniteAdeleRing (𝓞 L) L)ˣ)) :=
  isCompact_univ_pi fun _ ↦ isCompact_integralUnits _ _

variable {L σ} in
/-- The families of everywhere integral units contain every compact subgroup. -/
private theorem le_integralFamilies {V : Subgroup (σ → (FiniteAdeleRing (𝓞 L) L)ˣ)}
    (hV : IsCompact (V : Set (σ → (FiniteAdeleRing (𝓞 L) L)ˣ))) : V ≤ integralFamilies L σ :=
  fun _ hx i _ ↦ le_integralUnits_of_isCompact (H := V.map (Pi.evalMonoidHom _ i))
    (hV.image (continuous_apply i)) ⟨_, hx, rfl⟩

/-- Principal and everywhere integral families together have finite index, by finiteness of the
class group. -/
private theorem finiteIndex_principalFamilies_sup_integralFamilies [Finite σ] :
    (principalFamilies L σ ⊔ integralFamilies L σ).FiniteIndex := by
  have := Fintype.ofFinite σ
  let C := integralUnits (𝓞 L) L ⊔ (unitEmbedding (𝓞 L) L).range
  have hC : C.index ≠ 0 :=
    (finiteIndex_integralUnits_sup_range_unitEmbedding (𝓞 L) L).index_ne_zero
  have : (Subgroup.pi Set.univ fun _ : σ ↦ C).FiniteIndex :=
    ⟨by rw [subgroup_index_pi_univ]; exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ hC⟩
  refine Subgroup.finiteIndex_of_le (H := Subgroup.pi Set.univ fun _ : σ ↦ C) fun x hx ↦ ?_
  choose u hu r hr h using fun i ↦ Subgroup.mem_sup.1 (hx i trivial)
  rw [← funext h, sup_comm]
  exact Subgroup.mul_mem_sup (fun i _ ↦ hu i) fun i _ ↦ hr i

/-- The everywhere integral principal families form a finitely generated group, by Dirichlet's unit
theorem. -/
private theorem isMulFG_principalFamilies_inf_integralFamilies [Finite σ] :
    IsMulFG ↥(principalFamilies L σ ⊓ integralFamilies L σ) := by
  have : IsMulFG ↥((unitEmbedding (𝓞 L) L).range ⊓ integralUnits (𝓞 L) L) := by
    rw [← Subgroup.map_comap_eq, comap_unitEmbedding_integralUnits]
    infer_instance
  let f (i : σ) : ↥(principalFamilies L σ ⊓ integralFamilies L σ) →*
      ↥((unitEmbedding (𝓞 L) L).range ⊓ integralUnits (𝓞 L) L) :=
    ((Pi.evalMonoidHom (fun _ ↦ (FiniteAdeleRing (𝓞 L) L)ˣ) i).comp
      (principalFamilies L σ ⊓ integralFamilies L σ).subtype).codRestrict _
        fun x ↦ ⟨x.property.left i trivial, x.property.right i trivial⟩
  exact .of_injective (MonoidHom.pi f) fun _ _ h ↦
    Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

end Families

/-! ### Galois descent for finite adelic points -/

section Descent

variable (F L H : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [CommRing H] [HopfAlgebra F H]

private local instance (priority := 50) : Algebra F (FiniteAdeleRing (𝓞 L) L) :=
  Algebra.compHom _ (algebraMap F L)

private local instance (priority := 50) : IsScalarTower F L (FiniteAdeleRing (𝓞 L) L) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The points of `G` over the finite adeles of the extension `L` of `F`. -/
private abbrev PointsOver := WithConv (H →ₐ[F] FiniteAdeleRing (𝓞 L) L)

/-- The extension map of finite adeles as a homomorphism of `F`-algebras. -/
private def extensionAlgHom : FiniteAdeleRing (𝓞 F) F →ₐ[F] FiniteAdeleRing (𝓞 L) L where
  toRingHom := finiteAdeleExtension (𝓞 F) F (𝓞 L) L
  commutes' := finiteAdeleExtension_algebraMap (𝓞 F) F (𝓞 L) L

private theorem extensionAlgHom_injective : Function.Injective (extensionAlgHom F L) :=
  finiteAdeleExtension_injective (𝓞 F) F (𝓞 L) L

/-- The extension of points `G(𝔸_{F,f}) → G(𝔸_{L,f})`. -/
private def pointsExtension : FiniteAdelicPoints (𝓞 F) F H →* PointsOver F L H :=
  AlgHom.mapValue (extensionAlgHom F L)

private theorem pointsExtension_injective : Function.Injective (pointsExtension F L H) :=
  AlgHom.mapValue_injective (extensionAlgHom_injective F L)

private theorem isClosedEmbedding_pointsExtension : IsClosedEmbedding (pointsExtension F L H) :=
  AlgHom.isClosedEmbedding_mapValue (isClosedEmbedding_finiteAdeleExtension (𝓞 F) F (𝓞 L) L)

/-- The diagonal `G(L) → G(𝔸_{L,f})`. -/
private def diagonalOver : WithConv (H →ₐ[F] L) →* PointsOver F L H :=
  AlgHom.mapValue ((Algebra.ofId L (FiniteAdeleRing (𝓞 L) L)).restrictScalars F)

/-- The Galois action on the points of `G` over the finite adeles of `L`. -/
private def galoisAction : (L ≃ₐ[F] L) →* MulAut (PointsOver F L H) where
  toFun s := (AlgEquiv.ofCommutes (finiteAdeleGaloisAction F L s) fun x ↦ by
    rw [IsScalarTower.algebraMap_apply F L, finiteAdeleGaloisAction_algebraMap,
      AlgEquiv.commutes]).mapValueMulEquiv
  map_one' := by ext x h; simp
  map_mul' s t := by ext x h; simp

variable {F L H}

omit [NumberField F] in
private theorem galoisAction_apply_apply (s : L ≃ₐ[F] L) (x : PointsOver F L H) (h : H) :
    (galoisAction F L H s x).ofConv h = finiteAdeleGaloisAction F L s (x.ofConv h) := by
  simp [galoisAction]

omit [NumberField F] in
private theorem continuous_galoisAction (s : L ≃ₐ[F] L) : Continuous (galoisAction F L H s) :=
  continuous_withConv_iff.2 fun h ↦ by
    simp only [galoisAction_apply_apply, finiteAdeleGaloisAction_apply]
    exact (continuous_finiteAdeleEquiv L L _).comp (continuous_eval_ofConv h)

omit [NumberField F] in
/-- The diagonal is Galois equivariant. -/
private theorem galoisAction_diagonalOver (s : L ≃ₐ[F] L) (g : WithConv (H →ₐ[F] L)) :
    galoisAction F L H s (diagonalOver F L H g) =
      diagonalOver F L H (AlgHom.mapValue (s : L →ₐ[F] L) g) := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [galoisAction_apply_apply]
  simp [diagonalOver]

/-- The two ways from `G(F)` to `G(𝔸_{L,f})` agree. -/
private theorem pointsExtension_finiteDiagonal (g : WithConv (H →ₐ[F] F)) :
    pointsExtension F L H (finiteDiagonal (𝓞 F) F H g) =
      diagonalOver F L H (AlgHom.mapValue (Algebra.ofId F L) g) := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  simp [pointsExtension, diagonalOver, IsScalarTower.algebraMap_apply F L (FiniteAdeleRing (𝓞 L) L)]

variable [IsGalois F L]

/-- `G(𝔸_{F,f})` is the group of Galois-fixed points of `G(𝔸_{L,f})`. -/
private theorem mem_range_pointsExtension_iff {x : PointsOver F L H} :
    x ∈ (pointsExtension F L H).range ↔ ∀ s, galoisAction F L H s x = x := by
  rw [MonoidHom.mem_range, ← MonoidHom.mem_mrange, pointsExtension,
    AlgHom.mem_mrange_mapValue_iff (extensionAlgHom_injective F L)]
  refine (forall_congr' fun h ↦ mem_range_finiteAdeleExtension_iff F L).trans ?_
  rw [forall_comm]
  refine forall_congr' fun s ↦ ?_
  rw [← WithConv.ofConv_injective.eq_iff, AlgHom.ext_iff]
  simp only [galoisAction_apply_apply]

/-- An adelic point of `G` over `F` is rational as soon as it is rational over `L`. -/
private theorem range_finiteDiagonal_eq_comap :
    (finiteDiagonal (𝓞 F) F H).range =
      (diagonalOver F L H).range.comap (pointsExtension F L H) := by
  refine le_antisymm ?_ fun y ⟨z, hz⟩ ↦ ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, (pointsExtension_finiteDiagonal g).symm⟩
  -- The values of `z` are Galois-fixed, since those of `y` are.
  have hzF : z ∈ MonoidHom.mrange (AlgHom.mapValue (H := H) (Algebra.ofId F L)) := by
    refine (AlgHom.mem_mrange_mapValue_iff (algebraMap F L).injective).2 fun h ↦ ?_
    refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun s ↦ ?_
    have hs := mem_range_pointsExtension_iff.1 ⟨y, rfl⟩ s
    rw [← hz, galoisAction_diagonalOver] at hs
    refine FiniteAdeleRing.algebraMap_injective L (RingOfIntegers.not_isField L) ?_
    simpa [diagonalOver] using DFunLike.congr_fun (congrArg ofConv hs) h
  obtain ⟨g, rfl⟩ := hzF
  exact ⟨g, pointsExtension_injective F L H ((pointsExtension_finiteDiagonal g).trans hz)⟩

/-! ### The class number of a torus split by a Galois extension -/

variable {σ : Type*} (e : MonoidAlgebra L (Multiplicative (σ →₀ ℤ)) ≃ₐc[L] L ⊗[F] H)

/-- The subgroup of `G(𝔸_{L,f})` of families of everywhere integral units. -/
private def integralPoints : Subgroup (PointsOver F L H) :=
  (integralFamilies L σ).comap (splitPoints (FiniteAdeleRing (𝓞 L) L) e).toMonoidHom

omit [NumberField F] [IsGalois F L] in
/-- Rational points correspond to families of principal finite ideles. -/
private theorem range_diagonalOver_eq_comap :
    (diagonalOver F L H).range =
      (principalFamilies L σ).comap (splitPoints (FiniteAdeleRing (𝓞 L) L) e).toMonoidHom := by
  have h (g : WithConv (H →ₐ[F] L)) (i : σ) :
      splitPoints (FiniteAdeleRing (𝓞 L) L) e (diagonalOver F L H g) i =
        FiniteAdeleRing.unitEmbedding (𝓞 L) L (splitPoints L e g i) :=
    (splitPoints_mapValue e _ g i).trans <| Units.ext <| by simp
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨g, rfl⟩ i -
    exact ⟨splitPoints L e g i, (h g i).symm⟩
  · choose u hu using fun i ↦ hx i trivial
    refine ⟨(splitPoints L e).symm u, (splitPoints _ e).injective <| funext fun i ↦ ?_⟩
    rw [h, MulEquiv.apply_symm_apply]
    exact hu i

omit [NumberField F] [IsGalois F L] in
private theorem isCompact_integralPoints : IsCompact (integralPoints e : Set (PointsOver F L H)) :=
  (isHomeomorph_splitPoints e).isClosedEmbedding.isCompact_preimage (isCompact_integralFamilies L σ)

omit [NumberField F] [IsGalois F L] in
/-- The integral points contain every compact subgroup, so they are Galois-stable. -/
private theorem galoisAction_mem_integralPoints (s : L ≃ₐ[F] L) {x : PointsOver F L H}
    (hx : x ∈ integralPoints e) : galoisAction F L H s x ∈ integralPoints e := by
  let f : PointsOver F L H →* (σ → (FiniteAdeleRing (𝓞 L) L)ˣ) :=
    (splitPoints (FiniteAdeleRing (𝓞 L) L) e).toMonoidHom.comp
      (MulEquiv.toMonoidHom (galoisAction F L H s))
  have hf : Continuous f := (isHomeomorph_splitPoints e).continuous.comp (continuous_galoisAction s)
  exact le_integralFamilies (V := (integralPoints e).map f)
    ((isCompact_integralPoints e).image hf) ⟨x, hx, rfl⟩

/-- For a torus split by `L`, the rational points and the points of `G(𝔸_{F,f})` that are integral
over `L` together have finite index. -/
private theorem finiteIndex_range_finiteDiagonal_sup_comap_integralPoints
    [Coalgebra.IsCocomm F H] [Finite σ] :
    ((finiteDiagonal (𝓞 F) F H).range ⊔
      (integralPoints e).comap (pointsExtension F L H)).FiniteIndex := by
  have : FiniteDimensional F L := .of_restrictScalars_finite ℚ F L
  let Φ : PointsOver F L H →* (σ → (FiniteAdeleRing (𝓞 L) L)ˣ) :=
    (splitPoints (FiniteAdeleRing (𝓞 L) L) e).toMonoidHom
  have hΦ : Function.Bijective Φ := (splitPoints (FiniteAdeleRing (𝓞 L) L) e).bijective
  have : ((diagonalOver F L H).range ⊔ integralPoints e).FiniteIndex := by
    have := finiteIndex_principalFamilies_sup_integralFamilies L σ
    rw [range_diagonalOver_eq_comap e, integralPoints,
      Subgroup.comap_sup_eq (splitPoints _ e).toMonoidHom _ _ hΦ.surjective]
    infer_instance
  have hfg : IsMulFG ↥((diagonalOver F L H).range ⊓ integralPoints e) := by
    have := isMulFG_principalFamilies_inf_integralFamilies L σ
    rw [range_diagonalOver_eq_comap e, integralPoints, ← Subgroup.comap_inf]
    exact .of_injective (Φ.subgroupComap _) fun _ _ h ↦
      Subtype.ext (hΦ.injective (congrArg Subtype.val h))
  let := MulDistribMulAction.compHom (PointsOver F L H) (galoisAction F L H)
  -- This is the definition of `MulDistribMulAction.compHom`.
  have hsmul (s : L ≃ₐ[F] L) (x : PointsOver F L H) : s • x = galoisAction F L H s x := rfl
  rw [range_finiteDiagonal_eq_comap (L := L)]
  refine Subgroup.finiteIndex_comap_sup_comap_of_range_eq_fixedPoints (G := L ≃ₐ[F] L)
    ?_ (fun s x hx ↦ ?_) hfg ?_
  · rintro s _ ⟨g, rfl⟩
    rw [hsmul, galoisAction_diagonalOver]
    exact ⟨_, rfl⟩
  · rw [hsmul]
    exact galoisAction_mem_integralPoints e s hx
  · ext x
    simp only [mem_range_pointsExtension_iff, FixedPoints.mem_subgroup, hsmul]

include e in
/-- For a torus split by `L`, the rational points and an open subgroup together have finite
index. -/
private theorem finiteIndex_range_finiteDiagonal_sup_of_split [Coalgebra.IsCocomm F H] [Finite σ]
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F H))) :
    ((finiteDiagonal (𝓞 F) F H).range ⊔ U).FiniteIndex := by
  set D := (finiteDiagonal (𝓞 F) F H).range
  let V := (integralPoints e).comap (pointsExtension F L H)
  have hV : IsCompact (V : Set (FiniteAdelicPoints (𝓞 F) F H)) :=
    (isClosedEmbedding_pointsExtension F L H).isCompact_preimage (isCompact_integralPoints e)
  have hDV : (D ⊔ V).index ≠ 0 :=
    (finiteIndex_range_finiteDiagonal_sup_comap_integralPoints e).index_ne_zero
  -- `U` has finite index in the compact group `V`, so `D ⊔ U` has finite index in `D ⊔ V`.
  have hUV : (D ⊔ U).relIndex V ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_left le_sup_right)
      (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hU hV)
  rw [← Subgroup.relIndex_sup_right] at hUV
  have hle : D ⊔ V ≤ V ⊔ (D ⊔ U) := sup_le (le_sup_left.trans le_sup_right) le_sup_left
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_top_right] at hDV ⊢
  exact Subgroup.relIndex_ne_zero_trans (mt (Subgroup.relIndex_eq_zero_of_le_right hle) hUV) hDV

end Descent

/-! ### The class number of a torus -/

variable (R : Type*) {F : Type u} [CommRing R] [IsDedekindDomain R] [Algebra.IsIntegral ℤ R]
  [Field F] [NumberField F] [Algebra R F] [IsFractionRing R F] {T : FiniteTypeCommHopfAlgCat.{u} F}

/-- The case `R = 𝓞 F` of `finiteIndex_range_finiteDiagonal_sup`. -/
private theorem finiteIndex_range_finiteDiagonal_sup_ringOfIntegers
    (hT : torusCommHopfAlgProperty F T) {U : Subgroup (FiniteAdelicPoints (𝓞 F) F T.obj)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F T.obj))) :
    ((finiteDiagonal (𝓞 F) F T.obj).range ⊔ U).FiniteIndex := by
  have := hT.isCocomm
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_split
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff _ _).1 hL
  have : NumberField L := .of_module_finite F L
  exact finiteIndex_range_finiteDiagonal_sup_of_split (L := L) (CommHopfAlgCat.ofIso <|
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} L) (CommHopfAlgCat.{u} L)).mapIso i) hU

/-- **Finiteness of the class number of a torus**, as a statement about indices. For a torus `T`
over a number field `F` and an open subgroup `U` of `T(𝔸_{F,f})`, the subgroup `T(F) U` of
`T(𝔸_{F,f})` has finite index. The finite adeles are formed with a Dedekind domain `R` that is
integral over `ℤ` with fraction field `F`, such as `𝓞 F`, or `ℤ` for `F = ℚ`. -/
theorem finiteIndex_range_finiteDiagonal_sup (hT : torusCommHopfAlgProperty F T)
    {U : Subgroup (FiniteAdelicPoints R F T.obj)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F T.obj))) :
    ((finiteDiagonal R F T.obj).range ⊔ U).FiniteIndex := by
  -- `R` is the ring of integers of `F`, so the finite adeles may be formed with `𝓞 F`.
  have : IsIntegralClosure R ℤ F := .of_isIntegrallyClosed R ℤ F
  let i : R ≃ₐ[ℤ] 𝓞 F := IsIntegralClosure.equiv ℤ R F (𝓞 F)
  let : Algebra R (𝓞 F) := i.toRingHom.toAlgebra
  have : IsScalarTower R (𝓞 F) F :=
    .of_algebraMap_eq fun r ↦ (IsIntegralClosure.algebraMap_equiv ℤ R F (𝓞 F) r).symm
  have : Algebra.IsIntegral R (𝓞 F) := .tower_top (R := ℤ)
  let j := finiteAdelicPointsExtensionContinuousMulEquiv R F T.obj (𝓞 F)
  have hU' : IsOpen (U.map j.toMulEquiv.toMonoidHom : Set (FiniteAdelicPoints (𝓞 F) F T.obj)) :=
    j.toHomeomorph.isOpenMap _ hU
  have h := finiteIndex_range_finiteDiagonal_sup_ringOfIntegers hT hU'
  have hj : (finiteDiagonal (𝓞 F) F T.obj).range =
      (finiteDiagonal R F T.obj).range.map j.toMulEquiv.toMonoidHom := by
    rw [MonoidHom.map_range]
    congr 1
    ext1 g
    exact (finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal g).symm
  rw [hj, ← Subgroup.map_sup] at h
  exact ⟨(Subgroup.index_map_equiv _ j.toMulEquiv).symm.trans_ne h.index_ne_zero⟩

/-- **Finiteness of the class number of a torus.** For a torus `T` over a number field `F` and an
open subgroup `U` of `T(𝔸_{F,f})`, the double coset space `T(F) \ T(𝔸_{F,f}) / U` is finite. The
finite adeles are formed with a Dedekind domain `R` that is integral over `ℤ` with fraction field
`F`, such as `𝓞 F`, or `ℤ` for `F = ℚ`. -/
theorem finite_doubleCosetQuotient_finiteDiagonal (hT : torusCommHopfAlgProperty F T)
    {U : Subgroup (FiniteAdelicPoints R F T.obj)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F T.obj))) :
    Finite (DoubleCoset.Quotient ((finiteDiagonal R F T.obj).range :
      Set (FiniteAdelicPoints R F T.obj)) U) := by
  have := hT.isCocomm
  have := finiteIndex_range_finiteDiagonal_sup R hT hU
  exact finite_doubleCosetQuotient_of_finiteIndex_sup _ U

end

end TauCeti.AdelicPoints
