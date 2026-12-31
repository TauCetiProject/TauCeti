/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Inflation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ConjClasses

/-!
# The cohomological invariant of two rational points that are conjugate over an extension

Let `G = Spec H` be an affine group over a commutative ring `R`, let `L` be a commutative
`R`-algebra, for instance a Galois extension of a field `R`, and let `g` and `g'` be elements of
`G(R)` that are conjugate in `G(L)`, say `y * g * y⁻¹ = g'`. The elements `y⁻¹ * γ(y)`, for `γ` in
`Gal(L/R)`, centralize `g`, and they form a cocycle. Its class

`inv(g, g') ∈ H¹(Gal(L/R), Z(L))`,

for the centralizer `Z` of `g` in `G`, does not depend on `y`. In the notation `g' = x⁻¹ * g * x` it
is the class of `γ ↦ x * γ(x)⁻¹`.

If `R` is the ring of invariants of `Gal(L/R)` in `L`, then `inv(g, -)` is a bijection from the
conjugacy classes of `G(R)` in the conjugacy class of `g` in `G(L)` to the kernel of
`H¹(Gal(L/R), Z(L)) → H¹(Gal(L/R), G(L))`. The invariant is compatible with inflation to a larger
extension.

This is the case of points of affine groups of the results on `TauCeti.NonabelianH1.conjInvariant`
for a group with a continuous action.

## Main definitions

* `TauCeti.GaloisPoints.conjInvariant`: the invariant `inv(g, g')`.
* `TauCeti.GaloisPoints.conjClassesEquivKerMap`: the bijection from the rational conjugacy classes
  in the conjugacy class of `g` in `G(L)` to the kernel.

## Main results

* `TauCeti.GaloisPoints.conjInvariant_eq_mk`: its value, for every conjugator `y`.
* `TauCeti.GaloisPoints.conjInvariant_eq_conjInvariant_iff`: it separates the conjugacy classes of
  `G(R)`.
* `TauCeti.GaloisPoints.map_conjInvariant` and `TauCeti.GaloisPoints.exists_conjInvariant_eq`: the
  invariants are the classes that become trivial in the cohomology of `G`.
* `TauCeti.GaloisPoints.infl_conjInvariant`: compatibility with inflation.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4, Corollary 1 to Proposition 36.
* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §4.1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §2.3.
-/

public section

open AlgHom TauCeti.HopfIdeal WithConv

namespace TauCeti.GaloisPoints

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

section Centralizer

variable (g : WithConv (H →ₐ[R] R)) (L : Type*) [CommRing L] [Algebra R L]

/-- The inclusion of the centralizer of `g` is injective on Galois points. -/
theorem map_mkPointCentralizer_injective :
    Function.Injective (map L (mkPointCentralizer {g})) := by
  refine Function.Injective.of_comp_right (g := equiv R (CommHopfAlgCat.quotient (.of R H)
    (pointCentralizer {g})) L) ?_ (equiv _ _ L).surjective
  rw [show ⇑(map L (mkPointCentralizer {g})) ∘ equiv _ _ L = _ from funext (map_equiv _)]
  exact (equiv R H L).injective.comp (mapDomain_mkPointCentralizer_injective {g} L)

/-- The image of the centralizer of `g` in `G(L)` is the centralizer of the element `g` of
`G(L)`. -/
theorem range_map_mkPointCentralizer :
    (map L (mkPointCentralizer {g}) : GaloisPoints R (CommHopfAlgCat.quotient (.of R H)
      (pointCentralizer {g})) L →* GaloisPoints R H L).range =
        Subgroup.centralizer {ofRational R H L g} := by
  have hc : (map L (mkPointCentralizer {g}) : GaloisPoints R (CommHopfAlgCat.quotient (.of R H)
      (pointCentralizer {g})) L →* GaloisPoints R H L).comp (equiv _ _ L).toMonoidHom =
        (equiv R H L).toMonoidHom.comp (BialgHom.mapDomain (mkPointCentralizer {g})) :=
    MonoidHom.ext (map_equiv _)
  rw [← MonoidHom.range_comp_of_surjective _ (equiv _ _ L).toMonoidHom (equiv _ _ L).surjective,
    hc, MonoidHom.range_comp, range_mapDomain_mkPointCentralizer_singleton,
    MulEquiv.toMonoidHom_eq_coe, MulEquiv.map_centralizer, Set.image_singleton, ofRational_apply]

/-- The inclusion of the centralizer of `g` is a topological embedding of discrete groups. -/
theorem isEmbedding_map_mkPointCentralizer :
    Topology.IsEmbedding (map L (mkPointCentralizer {g})) :=
  (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
    (map_mkPointCentralizer_injective g L) fun _ _ ↦ isOpen_discrete _).isEmbedding

end Centralizer

variable {L : Type*} [CommRing L] [Algebra R L] {g g' g'' : WithConv (H →ₐ[R] R)}

/-- The inclusion of the centralizer is equivariant, in the form that `NonabelianH1.conjInvariant`
expects. -/
private theorem map_id_smul [TopologicalSpace Gal(L/R)] (γ : Gal(L/R))
    (x : GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L) :
    map L (mkPointCentralizer {g}) (ContinuousMonoidHom.id Gal(L/R) γ • x) =
      γ • map L (mkPointCentralizer {g}) x :=
  map_smul _ γ x

/-- A rational point conjugate to `g` over `L` is a fixed point in the conjugacy class of `g`. -/
private theorem ofRational_mem_fixedConjClass
    (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g')) :
    ofRational R H L g' ∈ fixedConjClass Gal(L/R) (ofRational R H L g) := by
  refine mem_fixedConjClass_iff.2 ⟨?_, fun γ ↦ smul_ofRational γ g'⟩
  rw [ofRational_apply, ofRational_apply]
  exact MonoidHom.map_isConj (equiv R H L).toMonoidHom h

variable [TopologicalSpace Gal(L/R)] [ContinuousSMul Gal(L/R) (GaloisPoints R H L)]

variable (g g') in
/-- **The invariant** `inv(g, g')` of two elements `g` and `g'` of `G(R)` that are conjugate in
`G(L)`: the class of the cocycle `γ ↦ y⁻¹ * γ(y)` in the centralizer of `g`, for any `y` with
`y * g * y⁻¹ = g'` (`TauCeti.GaloisPoints.conjInvariant_eq_mk`). -/
noncomputable def conjInvariant
    (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g')) :
    NonabelianH1 Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L) :=
  NonabelianH1.conjInvariant (fun γ ↦ smul_ofRational γ g) (range_map_mkPointCentralizer g L)
    map_id_smul (isEmbedding_map_mkPointCentralizer g L)
    ⟨_, ofRational_mem_fixedConjClass h⟩

variable
  (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g'))

/-- **The value of the invariant.** If `y * g * y⁻¹ = g'`, then `inv(g, g')` is the class of the
cocycle `γ ↦ y⁻¹ * γ(y)`. The cocycle exists by `exists_cocycle_map_mkPointCentralizer_eq`. -/
theorem conjInvariant_eq_mk {y : WithConv (H →ₐ[R] L)}
    (hy : y * AlgHom.mapValue (Algebra.ofId R L) g * y⁻¹ = AlgHom.mapValue (Algebra.ofId R L) g')
    {c : NonabelianH1.Cocycle Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L)}
    (hc : ∀ γ, map L (mkPointCentralizer {g}) (c γ) = (equiv R H L y)⁻¹ * γ • equiv R H L y) :
    conjInvariant g g' h = .mk c := by
  rw [conjInvariant, NonabelianH1.conjInvariant_eq_mk_connecting (b := equiv R H L y) _ _ _ _
    (by simp only [ofRational_apply, ← map_mul, ← map_inv, hy]) fun γ ↦ ⟨c γ, hc γ⟩]
  exact congrArg _ ((NonabelianH1.Cocycle.eq_connecting_iff _ _ _).2 hc).symm

/-- If `y * g * y⁻¹ = g'`, then `γ ↦ y⁻¹ * γ(y)` is a cocycle with values in the centralizer of
`g`. -/
theorem exists_cocycle_map_mkPointCentralizer_eq {y : WithConv (H →ₐ[R] L)}
    (hy : y * AlgHom.mapValue (Algebra.ofId R L) g * y⁻¹ = AlgHom.mapValue (Algebra.ofId R L) g') :
    ∃ c : NonabelianH1.Cocycle Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L),
      ∀ γ, map L (mkPointCentralizer {g}) (c γ) = (equiv R H L y)⁻¹ * γ • equiv R H L y :=
  ⟨.connecting map_id_smul (isEmbedding_map_mkPointCentralizer g L) (equiv R H L y)
    (NonabelianH1.inv_mul_smul_mem_range_of_smul_mul_mul_inv_eq (fun γ ↦ smul_ofRational γ g)
      (range_map_mkPointCentralizer g L) fun γ ↦ by
        have hy' := congrArg (equiv R H L) hy
        rw [map_mul, map_mul, map_inv, ← ofRational_apply, ← ofRational_apply] at hy'
        rw [hy', smul_ofRational]),
    NonabelianH1.Cocycle.apply_connecting _ _ _⟩

/-- The invariant of `g` itself is trivial. -/
@[simp]
theorem conjInvariant_self
    (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g)) :
    conjInvariant g g h = 1 :=
  NonabelianH1.conjInvariant_self (fun γ ↦ smul_ofRational γ g)
    (range_map_mkPointCentralizer g L) _ _

/-- The invariant becomes trivial in the cohomology of `G`. This is a `simp↓` lemma so that it fires
before `simp` rewrites the abbreviation `mkPointCentralizer` in the left-hand side. -/
@[simp↓]
theorem map_conjInvariant :
    NonabelianH1.map (.id _) (map L (mkPointCentralizer {g})) (fun γ x ↦ map_smul _ γ x)
      (conjInvariant g g' h) = 1 :=
  NonabelianH1.map_conjInvariant _ _ _ _ _

section IsInvariant

variable [FaithfulSMul R L] [Algebra.IsInvariant R L Gal(L/R)]

/-- **The invariants separate the rational conjugacy classes.** Two elements have the same invariant
exactly when they are conjugate in `G(R)`. -/
theorem conjInvariant_eq_conjInvariant_iff
    (h' : IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g'')) :
    conjInvariant g g' h = conjInvariant g g'' h' ↔ IsConj g' g'' := by
  rw [conjInvariant, conjInvariant, NonabelianH1.conjInvariant_eq_conjInvariant_iff, isConj_iff,
    ← (fixedPointsEquiv R H L).toEquiv.exists_congr_right]
  refine exists_congr fun t ↦ ?_
  rw [Subtype.ext_iff, coe_smul_fixedConjClass, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    coe_fixedPointsEquiv, ← map_inv, ← map_mul, ← map_mul, (ofRational_injective R H L).eq_iff]

/-- The invariant `inv(g, g')` is trivial exactly when `g` and `g'` are conjugate in `G(R)`. -/
theorem conjInvariant_eq_one_iff : conjInvariant g g' h = 1 ↔ IsConj g g' := by
  rw [← conjInvariant_self (g := g) (.refl _), eq_comm, conjInvariant_eq_conjInvariant_iff]

/-- Every class that becomes trivial in the cohomology of `G` is an invariant. -/
theorem exists_conjInvariant_eq {z : NonabelianH1 Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L)}
    (hz : NonabelianH1.map (.id _) (map L (mkPointCentralizer {g})) (fun γ x ↦ map_smul _ γ x) z =
      1) :
    ∃ (g' : WithConv (H →ₐ[R] R)) (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g)
      (AlgHom.mapValue (Algebra.ofId R L) g')), conjInvariant g g' h = z := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := (NonabelianH1.map_eq_one_iff_mem_range_conjInvariant
    (fun γ ↦ smul_ofRational γ g) (range_map_mkPointCentralizer g L) map_id_smul
    (isEmbedding_map_mkPointCentralizer g L)).1 hz
  obtain ⟨hconj, hfix⟩ := mem_fixedConjClass_iff.1 hx
  obtain ⟨g', rfl⟩ := mem_range_ofRational_iff.2 hfix
  rw [ofRational_apply, ofRational_apply, (equiv R H L).isConj_apply_iff] at hconj
  exact ⟨g', hconj, rfl⟩

omit [TopologicalSpace Gal(L/R)] [ContinuousSMul Gal(L/R) (GaloisPoints R H L)]
  [FaithfulSMul R L] [Algebra.IsInvariant R L Gal(L/R)] in
/-- A representative of a rational class that maps to the class of `g` is conjugate to `g` over
`L`. -/
private theorem isConj_mapValue_out {q : ConjClasses (WithConv (H →ₐ[R] R))}
    (hq : ConjClasses.map (AlgHom.mapValue (Algebra.ofId R L)) q =
      .mk (AlgHom.mapValue (Algebra.ofId R L) g)) :
    IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) q.out) :=
  ConjClasses.mk_eq_mk_iff_isConj.1 (hq.symm.trans (by rw [← ConjClasses.map_mk, q.mk_out]))

variable (L g) in
/-- **Rational classes inside a conjugacy class of `G(L)`.** The invariant is a bijection from the
conjugacy classes of `G(R)` that map to the class of `g` in `G(L)` to the kernel of the map from the
cohomology of the centralizer of `g` to that of `G`. -/
noncomputable def conjClassesEquivKerMap :
    {q : ConjClasses (WithConv (H →ₐ[R] R)) //
      ConjClasses.map (AlgHom.mapValue (Algebra.ofId R L)) q =
        .mk (AlgHom.mapValue (Algebra.ofId R L) g)} ≃
    {z : NonabelianH1 Gal(L/R)
        (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L) //
      NonabelianH1.map (.id _) (map L (mkPointCentralizer {g})) (fun γ x ↦ map_smul _ γ x) z =
        1} :=
  Equiv.ofBijective
    (fun q ↦ ⟨conjInvariant g q.val.out (isConj_mapValue_out q.property), map_conjInvariant _⟩)
    ⟨fun q q' hq ↦ Subtype.ext <| by
      have h := (conjInvariant_eq_conjInvariant_iff (isConj_mapValue_out q.property)
        (isConj_mapValue_out q'.property)).1 (congrArg Subtype.val hq)
      rwa [← ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_out, ConjClasses.mk_out] at h,
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨g', h, rfl⟩ := exists_conjInvariant_eq hz
      have hq : ConjClasses.map (AlgHom.mapValue (Algebra.ofId R L)) (.mk g') =
          .mk (AlgHom.mapValue (Algebra.ofId R L) g) := by
        rwa [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
      refine ⟨⟨.mk g', hq⟩,
        Subtype.ext ((conjInvariant_eq_conjInvariant_iff (isConj_mapValue_out hq) h).2 ?_)⟩
      rw [← ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_out]⟩

/-- The bijection sends the class of `g'` to the invariant `inv(g, g')`. -/
theorem coe_conjClassesEquivKerMap_mk
    (hq : ConjClasses.map (AlgHom.mapValue (Algebra.ofId R L)) (.mk g') =
      .mk (AlgHom.mapValue (Algebra.ofId R L) g)) :
    (conjClassesEquivKerMap L g ⟨.mk g', hq⟩ : NonabelianH1 Gal(L/R) _) =
      conjInvariant g g' (by
        rwa [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm] at hq) := by
  refine (conjInvariant_eq_conjInvariant_iff (isConj_mapValue_out hq) _).2 ?_
  rw [← ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_out]

end IsInvariant

section Inflation

variable {k : Type*} [Field k] [_root_.HopfAlgebra k H] {L M : Type*} [Field L] [Algebra k L]
  [Normal k L] [Field M] [Algebra k M] [ContinuousSMul Gal(L/k) (GaloisPoints k H L)]
  [ContinuousSMul Gal(M/k) (GaloisPoints k H M)] {g g' : WithConv (H →ₐ[k] k)}

/-- **The invariant over a larger extension** `M` of `L` is the inflation of the invariant over
`L`. -/
@[simp]
theorem infl_conjInvariant (τ : L →ₐ[k] M)
    (h : IsConj (AlgHom.mapValue (Algebra.ofId k L) g) (AlgHom.mapValue (Algebra.ofId k L) g')) :
    infl _ τ (conjInvariant g g' h) = conjInvariant g g' (by
      simpa only [mapValue_mapValue_ofId] using (AlgHom.mapValue τ).map_isConj h) := by
  obtain ⟨y, hy⟩ := isConj_iff.1 h
  obtain ⟨c, hc⟩ := exists_cocycle_map_mkPointCentralizer_eq hy
  rw [conjInvariant_eq_mk h hy hc, infl_mk]
  refine (conjInvariant_eq_mk _ (y := AlgHom.mapValue τ y) ?_ fun γ ↦ ?_).symm
  · simpa only [map_mul, map_inv, mapValue_mapValue_ofId] using congrArg (AlgHom.mapValue τ) hy
  · rw [NonabelianH1.Cocycle.map_apply, map_mapValue, hc, map_mul, map_inv,
      mapValue_restrictNormalContinuousMonoidHom_smul, mapValue_equiv]

end Inflation

end TauCeti.GaloisPoints
