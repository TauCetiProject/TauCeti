/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic

/-!
# The dynamic big cell

The multiplication of the dynamic unipotent group with the opposite dynamic parabolic has
complementary tangent directions. The two subgroups meet in the identity, so multiplication
has unique factors over every value algebra. The equality of dimensions makes this product
dominant for smooth connected affine groups over fields. The same dimension argument applied to
open subsets of the product shows that their images contain dense opens. Distinct components
of the opposite parabolic would give disjoint opens in the ambient group. This gives geometric
connectedness of the parabolic and, by the limit morphism onto the Levi, of the Levi.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory WithConv

namespace BialgHom

open TauCeti TauCeti.Cocharacter TauCeti.AlgebraicGeometry

/-- The dynamic unipotent subgroup and the opposite dynamic parabolic have trivial
intersection on points over every base algebra. -/
theorem disjoint_unipotent_parabolic_opposite {R H : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (A : Type*) [CommRing A] [Algebra R A] :
    Disjoint (unipotent A l) (parabolic A l.oppositeCocharacter) := by
  rw [disjoint_iff, ← unipotent_inf_levi (A := A) (l := l),
    ← parabolic_inf_oppositeCocharacter (A := A) l]
  rw [← inf_assoc, inf_eq_left.mpr (unipotent_le_parabolic)]

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable (l : H →ₐc[R] LaurentPolynomial R)

/-- The Lie algebras of the dynamic unipotent subgroup and the opposite dynamic parabolic
are complementary submodules of the ambient Lie algebra. -/
theorem isCompl_lieSubalgebra_unipotent_parabolic_opposite
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] :
    IsCompl (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)).toSubmodule
      ((parabolicDefiningHopfIdeal l.oppositeCocharacter).lieSubalgebra (B := R)).toSubmodule := by
  rw [lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule,
    lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule]
  apply Submodule.isCompl_map
  simp only [adjointWeightSpace_oppositeCocharacter]
  let π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l
  let W := Derivation.adjointWeightSpace π
  have hneg :
      (⨆ n : ℤ, ⨆ (_ : 0 ≤ n), W (Multiplicative.ofAdd (-n))) =
        ⨆ n : ℤ, ⨆ (_ : n ≤ 0), W (Multiplicative.ofAdd n) := by
    refine le_antisymm (iSup₂_le fun n hn ↦ ?_) (iSup₂_le fun n hn ↦ ?_)
    · exact le_iSup₂_of_le (-n) (neg_nonpos.mpr hn) le_rfl
    · simpa only [neg_neg] using
        (le_iSup₂_of_le (-n) (neg_nonneg.mpr hn) le_rfl :
          W (Multiplicative.ofAdd (-(-n))) ≤ ⨆ i : ℤ, ⨆ (_ : 0 ≤ i), W (Multiplicative.ofAdd (-i)))
  -- The right summand uses nonpositive weights after negating the index.
  change IsCompl (⨆ n : ℤ, ⨆ (_ : 0 < n), W (Multiplicative.ofAdd n)) _
  rw [hneg]
  let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
  have hW := Derivation.isInternal_adjointWeightSpace π
  refine ⟨?_, codisjoint_iff.mpr ?_⟩
  · apply hW.submodule_iSupIndep.disjoint_biSup_biSup
      (s := {i : Multiplicative ℤ | 0 < i.toAdd})
      (t := {i : Multiplicative ℤ | i.toAdd ≤ 0})
    refine Set.disjoint_left.mpr fun i hpos hnonpos ↦ ?_
    simp only [Set.mem_ofPred_eq] at hpos hnonpos
    exact (not_lt_of_ge hnonpos) hpos
  · apply top_unique
    rw [← hW.submodule_iSup_eq_top]
    refine iSup_le fun i ↦ ?_
    by_cases hi : 0 < i.toAdd
    · exact le_sup_of_le_left (le_iSup₂_of_le i.toAdd hi le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le i.toAdd (le_of_not_gt hi) le_rfl)

/-- The coordinate morphism for multiplication of the dynamic unipotent subgroup by
the opposite dynamic parabolic. -/
noncomputable def bigCellCoordinateMap :
    H →ₐ[R] (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) :=
  (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R _) (Ideal.Quotient.mkₐ R _)).comp
    (Bialgebra.comulAlgHom R H)

/-- The coordinate morphism is comultiplication followed by the two quotient maps. -/
theorem bigCellCoordinateMap_toLinearMap :
    l.bigCellCoordinateMap.toLinearMap =
      TensorProduct.map (Ideal.Quotient.mkₐ R _).toLinearMap
        (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ Coalgebra.comul := (rfl)

private theorem comp_bigCellCoordinateMap_injective
    (A : Type*) [CommRing A] [Algebra R A] :
    Function.Injective fun f : _ →ₐ[R] A ↦ f.comp l.bigCellCoordinateMap := by
  let I := l.unipotentDefiningHopfIdeal
  let J := parabolicDefiningHopfIdeal l.oppositeCocharacter
  let G := _root_.CommHopfAlgCat.of R H
  let S := CommAlgCat.of R A
  let left (f : (H ⧸ I.toIdeal) ⊗[R] (H ⧸ J.toIdeal) →ₐ[R] A) :=
    f.comp Algebra.TensorProduct.includeLeft
  let right (f : (H ⧸ I.toIdeal) ⊗[R] (H ⧸ J.toIdeal) →ₐ[R] A) :=
    f.comp Algebra.TensorProduct.includeRight
  let u f := CommHopfAlgCat.quotientPointsHom G I S (toConv (left f))
  let p f := CommHopfAlgCat.quotientPointsHom G J S (toConv (right f))
  have hu (f) : u f ∈ unipotent A l := by
    rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := S) l]
    exact CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup G I S _
  have hp (f) : p f ∈ parabolic A l.oppositeCocharacter := by
    rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := S) l.oppositeCocharacter]
    exact CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup G J S _
  have hprod (f) : (u f * p f).ofConv = f.comp l.bigCellCoordinateMap := by
    apply toConv_injective
    rw [toConv_ofConv, bigCellCoordinateMap, ← AlgHom.comp_assoc, AlgHom.toConv_comp_comulAlgHom]
    simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight]
    apply congrArg₂ (· * ·)
    · apply ofConv_injective
      exact AlgHom.ext (CommHopfAlgCat.quotientPointsHom_apply_apply G I S (toConv (left f)))
    · apply ofConv_injective
      exact AlgHom.ext (CommHopfAlgCat.quotientPointsHom_apply_apply G J S (toConv (right f)))
  intro f g h
  have heq : u f * p f = u g * p g :=
    ofConv_injective ((hprod f).trans (h.trans (hprod g).symm))
  have hpair : (⟨u f, hu f⟩, ⟨p f, hp f⟩) =
      ((⟨u g, hu g⟩, ⟨p g, hp g⟩) : unipotent A l × parabolic A l.oppositeCocharacter) :=
    Subgroup.mul_injective_of_disjoint (l.disjoint_unipotent_parabolic_opposite A) heq
  apply Algebra.TensorProduct.ext
  · exact toConv_injective (CommHopfAlgCat.quotientPointsHom_injective G I S
      (congrArg (fun z ↦ z.1.val) hpair))
  · exact toConv_injective (CommHopfAlgCat.quotientPointsHom_injective G J S
      (congrArg (fun z ↦ z.2.val) hpair))

/-- Multiplication of the dynamic unipotent subgroup by the opposite parabolic is
universally injective. -/
theorem universallyInjective_specMap_bigCellCoordinateMap :
    UniversallyInjective (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  rw [UniversallyInjective.SpecMap_iff, CommRingCat.hom_ofHom]
  intro K _ a b hab
  let : Algebra R K := (a.comp (algebraMap R _)).toAlgebra
  let a₀ : _ →ₐ[R] K := { a with commutes' := fun _ ↦ rfl }
  let b₀ : _ →ₐ[R] K :=
    { b with
      commutes' := fun r ↦ by
        have hr := DFunLike.congr_fun hab (algebraMap R H r)
        -- Expose the algebra map application so `AlgHom.commutes` can rewrite it.
        change a (l.bigCellCoordinateMap (algebraMap R H r)) =
          b (l.bigCellCoordinateMap (algebraMap R H r)) at hr
        rw [AlgHom.commutes] at hr
        exact hr.symm }
  have h₀ : a₀.comp l.bigCellCoordinateMap = b₀.comp l.bigCellCoordinateMap :=
    AlgHom.ext fun x ↦ DFunLike.congr_fun hab x
  exact congrArg AlgHom.toRingHom (l.comp_bigCellCoordinateMap_injective K h₀)

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

private theorem ringKrullDim_bigCell [Algebra.Smooth k H] :
    ringKrullDim ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) = ringKrullDim H := by
  let I := l.unipotentDefiningHopfIdeal
  let J := parabolicDefiningHopfIdeal l.oppositeCocharacter
  let G := FiniteTypeCommHopfAlgCat.of k H
  let : Algebra.Smooth k (H ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal (H := G) l)
  let : Algebra.Smooth k (H ⧸ J.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal (H := G) l.oppositeCocharacter)
  let : IsNoetherianRing (H ⧸ I.toIdeal) := Algebra.FiniteType.isNoetherianRing k _
  rw [ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType,
    I.ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth,
    J.ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth, ← Nat.cast_add]
  exact (congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞))
    (Submodule.finrank_add_eq_of_isCompl
      l.isCompl_lieSubalgebra_unipotent_parabolic_opposite)).trans
    (HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹Algebra.Smooth k H›)

private theorem locallyOfFiniteType_specMap_bigCellCoordinateMap [Algebra.FiniteType k H] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  rw [CommRingCat.hom_ofHom]
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k H)
  rw [AlgHom.toRingHom_eq_coe, l.bigCellCoordinateMap.comp_algebraMap]
  exact RingHom.finiteType_algebraMap.mpr (FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _)

/-- Multiplication of the dynamic unipotent subgroup with the opposite dynamic parabolic is
dominant for a smooth connected affine group of finite type over a field. -/
theorem isDominant_specMap_bigCellCoordinateMap [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    IsDominant (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  let := l.locallyOfFiniteType_specMap_bigCellCoordinateMap
  let := l.universallyInjective_specMap_bigCellCoordinateMap
  let : IrreducibleSpace (Spec (CommRingCat.of H)) :=
    (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k
      (_root_.CommHopfAlgCat.of k H)).irreducibleSpace k _
  apply Scheme.Hom.isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le
  · rw [topologicalKrullDim_Spec]
    exact (ringKrullDim_lt_top_of_finiteType k H).ne
  · rw [topologicalKrullDim_Spec, topologicalKrullDim_Spec, l.ringKrullDim_bigCell]

/-- The coordinate map of multiplication of the dynamic unipotent subgroup with the opposite
dynamic parabolic is injective for a smooth connected affine group of finite type. -/
theorem injective_map_unipotent_parabolic_opposite_comp_comul [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    Function.Injective
      (TensorProduct.map
        (Ideal.Quotient.mkₐ k l.unipotentDefiningHopfIdeal.toIdeal).toLinearMap
        (Ideal.Quotient.mkₐ k
          (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul) := by
  let : IsReduced H := isReduced_of_smooth k H
  rw [← l.bigCellCoordinateMap_toLinearMap]
  exact (RingHom.denseRange_comap_iff_injective l.bigCellCoordinateMap.toRingHom).mp
    l.isDominant_specMap_bigCellCoordinateMap.denseRange

/-- The product with the opposite dynamic parabolic first is also schematically dominant. -/
theorem injective_map_parabolic_opposite_unipotent_comp_comul [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    Function.Injective
      (TensorProduct.map
        (Ideal.Quotient.mkₐ k
          (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal).toLinearMap
        (Ideal.Quotient.mkₐ k l.unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul) := by
  let P := H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal
  let U := H ⧸ l.unipotentDefiningHopfIdeal.toIdeal
  let f : H →ₐ[k] P := Ideal.Quotient.mkₐ _ _
  let g : H →ₐ[k] U := Ideal.Quotient.mkₐ _ _
  let e := (Algebra.TensorProduct.congr (HopfAlgebra.antipodeAlgEquiv (R := k) (A := U))
      (HopfAlgebra.antipodeAlgEquiv (R := k) (A := P))).trans (Algebra.TensorProduct.comm k U P)
  have h (x : H) :
      e (l.bigCellCoordinateMap (HopfAlgebra.antipode k x)) =
        (TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ Coalgebra.comul) x := by
    -- Inversion on the factors cancels inversion on the ambient group, reversing their order.
    rw [LinearMap.comp_apply, bigCellCoordinateMap, AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply, HopfAlgebra.antipode_comul_antidistrib_apply]
    generalize Coalgebra.comul (R := k) x = z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp [e, f, g, ← HopfAlgebra.Quotient.antipode_mk, HopfAlgebra.antipode_antipode]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  have hinj := l.injective_map_unipotent_parabolic_opposite_comp_comul
  rw [← l.bigCellCoordinateMap_toLinearMap] at hinj
  exact (HopfAlgebra.antipodeAlgEquiv (R := k) (A := H)).injective
    (by
      simpa only [HopfAlgebra.antipodeAlgEquiv_apply] using
        hinj (e.injective ((h x).trans (hxy.trans (h y).symm))))

/-- Over an algebraically closed field, every nonempty open of the product of the dynamic
unipotent subgroup and the opposite parabolic has image with dense interior. In particular,
this applies to the open connected components of the product. -/
theorem dense_interior_image_specMap_bigCellCoordinateMap
    [IsAlgClosed k] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (V : (Spec (CommRingCat.of ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)))).Opens)
    (hV : Set.Nonempty V.carrier) :
    Dense (interior
      ((Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) '' V.carrier)) := by
  let B := (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)
  let m := Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)
  let : HopfAlgebra k B := inferInstance
  let : Algebra.FiniteType k B := FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let : JacobsonSpace (Spec (CommRingCat.of B)) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp
      (isJacobsonRing_of_finiteType (A := k) (B := B))
  obtain ⟨x, hx, hclosed⟩ := nonempty_inter_closedPoints hV V.isOpen.isLocallyClosed
  obtain ⟨q, rfl⟩ := PrimeSpectrum.exists_kernelPoint_eq_of_isClosed (k := k) x hclosed
  have hdim : ringKrullDim H ≤ topologicalKrullDim V := by
    rw [← l.ringKrullDim_bigCell, topologicalKrullDim_opens_eq_iSup_ringKrullDim_stalk]
    refine le_iSup_of_le ⟨_, hx⟩ ?_
    rw [ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight,
      AlgHom.kernelPoint_asIdeal,
      HopfAlgebra.height_kernel_eq_height_augmentation (toConv q),
      ← HopfAlgebra.ringKrullDim_eq_height_augmentation (k := k)]
  let : LocallyOfFiniteType m := l.locallyOfFiniteType_specMap_bigCellCoordinateMap
  let : UniversallyInjective m := l.universallyInjective_specMap_bigCellCoordinateMap
  let : IrreducibleSpace (Spec (CommRingCat.of H)) :=
    (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k
      (_root_.CommHopfAlgCat.of k H)).irreducibleSpace k _
  have hdom : IsDominant (V.ι ≫ m) :=
    (V.ι ≫ m).isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le
      (by rw [topologicalKrullDim_Spec]; exact (ringKrullDim_lt_top_of_finiteType k H).ne)
      (by rwa [topologicalKrullDim_Spec])
  have hconstructible :=
    (TopologicalSpace.NoetherianSpace.isCompact V.carrier).isConstructible V.isOpen
  apply (m.isConstructible_image hconstructible).dense_interior
  have hrange : Set.range (fun x ↦ m (V.ι x)) = m '' V.carrier := by
    rw [Set.range_comp', Scheme.Opens.range_ι]
    rfl
  rw [← hrange]
  exact hdom.denseRange

private theorem connectedSpace_opposite_parabolic_of_isAlgClosed
    [IsAlgClosed k] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    ConnectedSpace
      (PrimeSpectrum (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) := by
  let U := H ⧸ l.unipotentDefiningHopfIdeal.toIdeal
  let P := H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal
  let X := Spec (CommRingCat.of (U ⊗[k] P))
  let m := Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)
  let : UniversallyInjective m := l.universallyInjective_specMap_bigCellCoordinateMap
  let : Nontrivial U := Bialgebra.nontrivial (A := U) k
  let : Nontrivial H := Bialgebra.nontrivial (A := H) k
  let : Nontrivial (U ⊗[k] P) := Bialgebra.nontrivial (A := U ⊗[k] P) k
  let : IrreducibleSpace X := by
    refine { toNonempty := inferInstanceAs (Nonempty (Spec (CommRingCat.of (U ⊗[k] P))))
             isPreirreducible_univ := ?_ }
    intro V W hV hW hVne hWne
    simp only [Set.univ_inter] at hVne hWne ⊢
    have dV := l.dense_interior_image_specMap_bigCellCoordinateMap ⟨V, hV⟩ hVne
    have dW := l.dense_interior_image_specMap_bigCellCoordinateMap ⟨W, hW⟩ hWne
    obtain ⟨y, hyV, hyW⟩ := dW.inter_open_nonempty _ isOpen_interior dV.nonempty
    obtain ⟨x, hx, rfl⟩ := interior_subset hyV
    obtain ⟨x', hx', hxx'⟩ := interior_subset hyW
    exact ⟨x, hx, m.injective hxx' ▸ hx'⟩
  let : ConnectedSpace (PrimeSpectrum (U ⊗[k] P)) := inferInstanceAs (ConnectedSpace X)
  exact RingHom.connectedSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.includeRight : P →ₐ[k] U ⊗[k] P).toRingHom
    (Algebra.TensorProduct.includeRight_injective (algebraMap k U).injective)

/-- For a smooth connected affine group of finite type, the dynamic parabolic of any
cocharacter is geometrically connected. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    geometricallyConnectedCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (parabolicDefiningHopfIdeal l)) := by
  let K := AlgebraicClosure k
  let G := _root_.CommHopfAlgCat.of k H
  let P := _root_.CommHopfAlgCat.quotient G (parabolicDefiningHopfIdeal l)
  let lK := l.baseChangeCocharacter K
  let : Algebra.Smooth K (K ⊗[k] H) := Algebra.Smooth.baseChange k H K
  let : ConnectedSpace (PrimeSpectrum (K ⊗[k] H)) :=
    ((geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k G).baseChange k K G)
      |>.connectedSpace
  have hc := lK.oppositeCocharacter.connectedSpace_opposite_parabolic_of_isAlgClosed
  rw [oppositeCocharacter_oppositeCocharacter] at hc
  let e := _root_.CommHopfAlgCat.ofIso
    (CommHopfAlgCat.quotientBaseChangeIso (H := G) (K := K) (parabolicDefiningHopfIdeal l))
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := K) P)) := by
    apply (PrimeSpectrum.homeomorphOfRingEquiv e.toAlgEquiv.toRingEquiv).connectedSpace_iff.mp
    exact (congrArg (fun I : HopfIdeal K (K ⊗[k] H) ↦
      ConnectedSpace (PrimeSpectrum ((K ⊗[k] H) ⧸ I.toIdeal)))
      (baseChangeHopfIdeal_parabolicDefiningHopfIdeal (S := K) l)).mpr hc
  exact geometricallyConnectedCommHopfAlgProperty.of_baseChange k K P
    (.of_connectedSpace K _)

/-- For a smooth connected affine group of finite type, the centralizer of a cocharacter
is geometrically connected. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    geometricallyConnectedCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (leviDefiningHopfIdeal l)) := by
  let f := (parabolicLimitToLeviCoordinateMap l).hom.toAlgHom
  exact geometricallyConnectedCommHopfAlgProperty.of_injective
    f (parabolicLimitToLeviCoordinateMap_injective l)
    l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal

end Field

end BialgHom
