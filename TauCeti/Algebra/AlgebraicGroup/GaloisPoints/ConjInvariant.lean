/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Inflation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.Group.Conj
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ConjClasses

/-!
# The cohomological invariant of two rational points that are conjugate over an extension

Let `G = Spec H` be an affine group over a commutative ring `R`, let `L` be a commutative
`R`-algebra, for instance a Galois extension of a field `R`, and let `g` and `g'` be elements of
`G(R)` that are conjugate in `G(L)`, say `y * g * y⁻¹ = g'`. The elements `y⁻¹ * γ(y)`, for `γ` in
`Gal(L/R)`, centralize `g`, and they form a cocycle. The action of `Gal(L/R)` on the discrete group
`G(L)` is assumed to be continuous, that is, each point is fixed by an open subgroup. This holds if
`L` is an algebraic extension of a field `R` and `H` is of finite type. The class of the cocycle

`inv(g, g') ∈ H¹(Gal(L/R), Z(L))`,

for the centralizer `Z` of `g` in `G`, does not depend on `y`. In the notation `g' = x⁻¹ * g * x` it
is the class of `γ ↦ x * γ(x)⁻¹`.

If `R → L` is injective and `R` is the ring of invariants of `Gal(L/R)` in `L`, then `inv(g, -)` is
a bijection from the conjugacy classes of `G(R)` in the conjugacy class of `g` in `G(L)` to the
kernel of `H¹(Gal(L/R), Z(L)) → H¹(Gal(L/R), G(L))`. For field extensions `L` and `M` of a field `k`
with `L/k` normal, and an embedding `L → M` over `k`, the invariant over `M` is the inflation of the
invariant over `L`.

This is the case of points of affine groups of the results on `TauCeti.NonabelianH1.conjInvariant`
for a group with a continuous action.

## Main definitions

* `WithConv.conjInvariant`: the invariant `inv(g, g')`.
* `WithConv.conjClassesEquivKerMap`: the bijection from the rational conjugacy classes in the
  conjugacy class of `g` in `G(L)` to the kernel.

## Main results

* `TauCeti.GaloisPoints.range_map_mkPointCentralizer`: the points of the centralizer of a set of
  rational points are the centralizer in `G(L)`.
* `WithConv.conjInvariant_def`: the invariant is `TauCeti.NonabelianH1.conjInvariant` of the points.
* `WithConv.conjInvariant_eq_mk`: its value, for every conjugator `y`.
* `WithConv.conjInvariant_eq_conjInvariant_iff`: it separates the conjugacy classes of `G(R)`.
* `WithConv.map_conjInvariant` and `WithConv.exists_conjInvariant_eq`: the invariants are the
  classes that become trivial in the cohomology of `G`.
* `WithConv.infl_conjInvariant`: compatibility with inflation.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4, Corollary 1 to Proposition 36.
* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §4.1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §2.3.
-/

public section

open TauCeti TauCeti.HopfIdeal

namespace TauCeti.GaloisPoints

/-- A rational point is always fixed by the Galois action. So it is a fixed point in the conjugacy
class of `g` in `G(L)` exactly when it is conjugate to `g` in `G(L)`. -/
theorem ofRational_mem_fixedConjClass_iff {R H L : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [CommSemiring L] [Algebra R L] {g g' : WithConv (H →ₐ[R] R)} :
    ofRational R H L g' ∈ fixedConjClass Gal(L/R) (ofRational R H L g) ↔
      IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g') := by
  rw [mem_fixedConjClass_iff, and_iff_left fun γ ↦ smul_ofRational γ g', ofRational_apply,
    ofRational_apply, (equiv R H L).isConj_apply_iff]

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

section Centralizer

variable (S : Set (WithConv (H →ₐ[R] R))) (L : Type*) [CommRing L] [Algebra R L]

/-- The image of the centralizer of a set `S` of rational points in `G(L)` is the centralizer of the
image of `S` in `G(L)`. -/
theorem range_map_mkPointCentralizer :
    (map L (mkPointCentralizer S) : GaloisPoints R (CommHopfAlgCat.quotient (.of R H)
      (pointCentralizer S)) L →* GaloisPoints R H L).range =
        Subgroup.centralizer (ofRational R H L '' S) := by
  have hc : (map L (mkPointCentralizer S) : GaloisPoints R (CommHopfAlgCat.quotient (.of R H)
      (pointCentralizer S)) L →* GaloisPoints R H L).comp (equiv _ _ L).toMonoidHom =
        (equiv R H L).toMonoidHom.comp (BialgHom.mapDomain (mkPointCentralizer S)) :=
    MonoidHom.ext (map_equiv _)
  rw [← MonoidHom.range_comp_of_surjective _ (equiv _ _ L).toMonoidHom (equiv _ _ L).surjective,
    hc, MonoidHom.range_comp, range_mapDomain_mkPointCentralizer]
  simp [MulEquiv.map_centralizer, Set.image_image, ofRational_apply]

/-- The image of the centralizer of `g` in `G(L)` is the centralizer of the element `g` of
`G(L)`. -/
theorem range_map_mkPointCentralizer_singleton {g : WithConv (H →ₐ[R] R)} :
    (map L (mkPointCentralizer {g}) : GaloisPoints R (CommHopfAlgCat.quotient (.of R H)
      (pointCentralizer {g})) L →* GaloisPoints R H L).range =
        Subgroup.centralizer {ofRational R H L g} := by
  rw [range_map_mkPointCentralizer, Set.image_singleton]

/-- The inclusion of the centralizer of a set of rational points is a topological embedding of
discrete groups. -/
theorem isEmbedding_map_mkPointCentralizer :
    Topology.IsEmbedding (map L (mkPointCentralizer S)) :=
  isEmbedding_map_of_surjective L (CommHopfAlgCat.mkQuotient_surjective _ _)

end Centralizer

variable {L : Type*} [CommRing L] [Algebra R L] {g g' : WithConv (H →ₐ[R] R)}

/-- If `y * g * y⁻¹ = g'`, then `γ ↦ y⁻¹ * γ(y)` is a cocycle with values in the centralizer of
`g`. -/
theorem exists_cocycle_map_mkPointCentralizer_eq [TopologicalSpace Gal(L/R)]
    [ContinuousSMul Gal(L/R) (GaloisPoints R H L)] {y : WithConv (H →ₐ[R] L)}
    (hy : y * AlgHom.mapValue (Algebra.ofId R L) g * y⁻¹ = AlgHom.mapValue (Algebra.ofId R L) g') :
    ∃ c : NonabelianH1.Cocycle Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L),
      ∀ γ, map L (mkPointCentralizer {g}) (c γ) = (equiv R H L y)⁻¹ * γ • equiv R H L y :=
  ⟨.connecting (fun γ x ↦ map_smul _ γ x) (isEmbedding_map_mkPointCentralizer {g} L)
    (equiv R H L y) (NonabelianH1.inv_mul_smul_mem_range_of_smul_mul_mul_inv_eq
      (fun γ ↦ smul_ofRational γ g) (range_map_mkPointCentralizer_singleton L) fun γ ↦ by
        have hy' : equiv R H L y * ofRational R H L g * (equiv R H L y)⁻¹ =
            ofRational R H L g' := by
          simp only [ofRational_apply, ← map_mul, ← map_inv, hy]
        rw [hy', smul_ofRational]),
    NonabelianH1.Cocycle.apply_connecting _ _ _⟩

end TauCeti.GaloisPoints

namespace WithConv

open GaloisPoints

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

variable {g g' g'' : WithConv (H →ₐ[R] R)} {L : Type*} [CommRing L] [Algebra R L]
  [TopologicalSpace Gal(L/R)] [ContinuousSMul Gal(L/R) (GaloisPoints R H L)]

variable (g g') in
/-- **The invariant** `inv(g, g')` of two elements `g` and `g'` of `G(R)` that are conjugate in
`G(L)`: the class of the cocycle `γ ↦ y⁻¹ * γ(y)` in the centralizer of `g`, for any `y` with
`y * g * y⁻¹ = g'` (`WithConv.conjInvariant_eq_mk`). The action of `Gal(L/R)` on `G(L)` is assumed
to be continuous. -/
noncomputable def conjInvariant
    (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g')) :
    NonabelianH1 Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L) :=
  NonabelianH1.conjInvariant (fun γ ↦ smul_ofRational γ g)
    (range_map_mkPointCentralizer_singleton L)
    -- This is `GaloisPoints.map_smul`. The bare term has a type with `γ` in place of
    -- `ContinuousMonoidHom.id _ γ`, and then `rw` does not recognize
    -- `NonabelianH1.conjInvariant` in the proofs below.
    (fun γ x ↦ by simp) (isEmbedding_map_mkPointCentralizer {g} L)
    ⟨_, ofRational_mem_fixedConjClass_iff.2 h⟩

variable
  (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g'))

/-- The invariant is the invariant `TauCeti.NonabelianH1.conjInvariant` of the points of `G(L)`
defined by `g` and `g'`, for the inclusion of the centralizer of `g`. -/
theorem conjInvariant_def :
    conjInvariant g g' h =
      NonabelianH1.conjInvariant (fun γ ↦ smul_ofRational γ g)
        (range_map_mkPointCentralizer_singleton L) (fun γ x ↦ GaloisPoints.map_smul _ γ x)
        (isEmbedding_map_mkPointCentralizer {g} L) ⟨_, ofRational_mem_fixedConjClass_iff.2 h⟩ :=
  (rfl)

/-- **The value of the invariant.** If `y * g * y⁻¹ = g'`, then `inv(g, g')` is the class of the
cocycle `γ ↦ y⁻¹ * γ(y)`. The cocycle exists by
`TauCeti.GaloisPoints.exists_cocycle_map_mkPointCentralizer_eq`. -/
theorem conjInvariant_eq_mk {y : WithConv (H →ₐ[R] L)}
    (hy : y * AlgHom.mapValue (Algebra.ofId R L) g * y⁻¹ = AlgHom.mapValue (Algebra.ofId R L) g')
    {c : NonabelianH1.Cocycle Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L)}
    (hc : ∀ γ, GaloisPoints.map L (mkPointCentralizer {g}) (c γ) =
      (GaloisPoints.equiv R H L y)⁻¹ * γ • GaloisPoints.equiv R H L y) :
    conjInvariant g g' h = .mk c := by
  rw [conjInvariant,
    NonabelianH1.conjInvariant_eq_mk_connecting (b := GaloisPoints.equiv R H L y) _ _ _ _
      (by simp only [ofRational_apply, ← map_mul, ← map_inv, hy]) fun γ ↦ ⟨c γ, hc γ⟩]
  exact congrArg _ ((NonabelianH1.Cocycle.eq_connecting_iff _ _ _).2 hc).symm

/-- The invariant of `g` itself is trivial. -/
@[simp]
theorem conjInvariant_self
    (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g) (AlgHom.mapValue (Algebra.ofId R L) g)) :
    conjInvariant g g h = 1 :=
  NonabelianH1.conjInvariant_self (fun γ ↦ smul_ofRational γ g)
    (range_map_mkPointCentralizer_singleton L) _ _

/-- The invariant becomes trivial in the cohomology of `G`. This is a `simp↓` lemma so that it fires
before `simp` rewrites the abbreviation `mkPointCentralizer` in the left-hand side. -/
@[simp↓]
theorem map_conjInvariant :
    NonabelianH1.map (.id _) (GaloisPoints.map L (mkPointCentralizer {g}))
      (fun γ x ↦ GaloisPoints.map_smul _ γ x) (conjInvariant g g' h) = 1 :=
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
  simp [Subtype.ext_iff, ← map_inv, ← map_mul, (ofRational_injective R H L).eq_iff]

/-- The invariant `inv(g, g')` is trivial exactly when `g` and `g'` are conjugate in `G(R)`. -/
theorem conjInvariant_eq_one_iff : conjInvariant g g' h = 1 ↔ IsConj g g' := by
  rw [← conjInvariant_self (g := g) (.refl _), eq_comm, conjInvariant_eq_conjInvariant_iff]

/-- Every class that becomes trivial in the cohomology of `G` is an invariant. -/
theorem exists_conjInvariant_eq {z : NonabelianH1 Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L)}
    (hz : NonabelianH1.map (.id _) (GaloisPoints.map L (mkPointCentralizer {g}))
      (fun γ x ↦ GaloisPoints.map_smul _ γ x) z = 1) :
    ∃ (g' : WithConv (H →ₐ[R] R)) (h : IsConj (AlgHom.mapValue (Algebra.ofId R L) g)
      (AlgHom.mapValue (Algebra.ofId R L) g')), conjInvariant g g' h = z := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := (NonabelianH1.map_eq_one_iff_mem_range_conjInvariant
    (fun γ ↦ smul_ofRational γ g) (range_map_mkPointCentralizer_singleton L)
    (fun γ x ↦ GaloisPoints.map_smul _ γ x) (isEmbedding_map_mkPointCentralizer {g} L)).1 hz
  obtain ⟨g', rfl⟩ := mem_range_ofRational_iff.2 (mem_fixedConjClass_iff.1 hx).2
  exact ⟨g', ofRational_mem_fixedConjClass_iff.1 hx, conjInvariant_def _⟩

variable (g L) in
/-- **Rational classes inside a conjugacy class of `G(L)`.** The invariant is a bijection from the
conjugacy classes of `G(R)` that map to the class of `g` in `G(L)` to the kernel of the map from the
cohomology of the centralizer of `g` to that of `G`. -/
noncomputable def conjClassesEquivKerMap :
    {q : ConjClasses (WithConv (H →ₐ[R] R)) //
      ConjClasses.map (AlgHom.mapValue (Algebra.ofId R L)) q =
        .mk (AlgHom.mapValue (Algebra.ofId R L) g)} ≃
    {z : NonabelianH1 Gal(L/R)
        (GaloisPoints R (CommHopfAlgCat.quotient (.of R H) (pointCentralizer {g})) L) //
      NonabelianH1.map (.id _) (GaloisPoints.map L (mkPointCentralizer {g}))
        (fun γ x ↦ GaloisPoints.map_smul _ γ x) z = 1} :=
  Equiv.ofBijective
    (fun q ↦ ⟨conjInvariant g q.val.out (ConjClasses.map_eq_mk_iff_isConj_out.1 q.property),
      map_conjInvariant _⟩)
    ⟨fun q q' hq ↦ Subtype.ext <| by
      have h := (conjInvariant_eq_conjInvariant_iff
        (ConjClasses.map_eq_mk_iff_isConj_out.1 q.property)
        (ConjClasses.map_eq_mk_iff_isConj_out.1 q'.property)).1 (congrArg Subtype.val hq)
      rwa [← ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_out, ConjClasses.mk_out] at h,
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨g', h, rfl⟩ := exists_conjInvariant_eq hz
      have hq := ConjClasses.map_mk_eq_mk_iff_isConj.2 h
      refine ⟨⟨.mk g', hq⟩, Subtype.ext ((conjInvariant_eq_conjInvariant_iff
        (ConjClasses.map_eq_mk_iff_isConj_out.1 hq) h).2 ?_)⟩
      rw [← ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_out]⟩

/-- The bijection sends the class of `g'` to the invariant `inv(g, g')`. This is a `simp↓` lemma for
the same reason as `map_conjInvariant`. -/
@[simp↓]
theorem coe_conjClassesEquivKerMap_mk
    (hq : ConjClasses.map (AlgHom.mapValue (Algebra.ofId R L)) (.mk g') =
      .mk (AlgHom.mapValue (Algebra.ofId R L) g)) :
    (conjClassesEquivKerMap g L ⟨.mk g', hq⟩ : NonabelianH1 Gal(L/R) _) =
      conjInvariant g g' (ConjClasses.map_mk_eq_mk_iff_isConj.1 hq) := by
  refine (conjInvariant_eq_conjInvariant_iff (ConjClasses.map_eq_mk_iff_isConj_out.1 hq) _).2 ?_
  rw [← ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_out]

end IsInvariant

section Inflation

variable {k : Type*} [Field k] [HopfAlgebra k H] {L M : Type*} [Field L] [Algebra k L]
  [Normal k L] [Field M] [Algebra k M] [ContinuousSMul Gal(L/k) (GaloisPoints k H L)]
  [ContinuousSMul Gal(M/k) (GaloisPoints k H M)] {g g' : WithConv (H →ₐ[k] k)}

/-- **The invariant over a larger extension** `M` of `L` is the inflation of the invariant over
`L`. -/
@[simp]
theorem infl_conjInvariant (τ : L →ₐ[k] M)
    (h : IsConj (AlgHom.mapValue (Algebra.ofId k L) g) (AlgHom.mapValue (Algebra.ofId k L) g')) :
    infl _ τ (conjInvariant g g' h) = conjInvariant g g' (by
      simpa only [AlgHom.mapValue_mapValue_ofId] using (AlgHom.mapValue τ).map_isConj h) := by
  obtain ⟨y, hy⟩ := isConj_iff.1 h
  obtain ⟨c, hc⟩ := exists_cocycle_map_mkPointCentralizer_eq hy
  rw [conjInvariant_eq_mk h hy hc, infl_mk]
  refine (conjInvariant_eq_mk _ (y := AlgHom.mapValue τ y) ?_ fun γ ↦ ?_).symm
  · simpa only [map_mul, map_inv, AlgHom.mapValue_mapValue_ofId] using
      congrArg (AlgHom.mapValue τ) hy
  · simp only [NonabelianH1.Cocycle.map_apply, map_mapValue, hc, map_mul, map_inv,
      mapValue_restrictNormalContinuousMonoidHom_smul, mapValue_equiv]

end Inflation

end WithConv
