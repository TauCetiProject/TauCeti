/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Quotient
import Mathlib.Algebra.GroupWithZero.Action.Regular

/-!
# The Bockstein triangle of a differential module reduced modulo a regular element

Let `d` be a square-zero endomorphism of a module `M` over a commutative ring `S`, and let `r : S`
act injectively on `M`. Reducing modulo `r` gives a short exact sequence of differential modules

`0 → M --r--> M --π--> P → 0`,

where `π` is a surjection whose kernel is `r M` and which intertwines `d` with a square-zero
endomorphism `q` of `P`. For instance `P = M ⧸ r M`; or, for a free module over a group ring and
an element `r` generating the kernel of the augmentation, the chains with coefficients reduced
along the augmentation. So `π` is allowed to be semilinear along a ring homomorphism
`σ : S →+* T`.

The homology of `q` is in general not the reduction of the homology of `d` modulo `r`. The
**Bockstein map** `δ : H(q) → H(d)` (`LinearMap.bockstein`) sends the class of `π b`, where
`d b = r a`, to the class of `a` (`LinearMap.bockstein_homologyπ`). Together with multiplication by
`r` and the map `π_*` induced on homology by `π`, it forms an exact triangle

`H(d) --r--> H(d) --π_*--> H(q) --δ--> H(d) --r--> H(d)`

(`LinearMap.exact_smul_homologyMap`, `LinearMap.exact_homologyMap_bockstein` and
`LinearMap.exact_bockstein_smul`). This is the long exact homology sequence of the short exact
sequence above, for modules without grading, where it closes up into a triangle; for complexes in
an abelian category it is Mathlib's `HomologicalComplex.HomologySequence`. Here the maps are
explicit on classes of elements and `π` may change the coefficient ring. Equivalently, there is a
short exact sequence

`0 → H(d) ⧸ r H(d) → H(q) → H(d)[r] → 0`,

the universal coefficient sequence for the change of coefficients from `S` to `S ⧸ (r)`. When `r`
is moreover regular on `S`, the cokernel `H(d) ⧸ r H(d)` is `S ⧸ (r) ⊗_S H(d)`
(`TensorProduct.quotTensorEquivQuotSMul`) and the `r`-torsion `H(d)[r]` is
`Tor₁^S(H(d), S ⧸ (r))` (`ModuleCat.torOneQuotientSpanSingletonIso`). So the classes of `H(q)` which
do not come from `H(d)` are measured by `Tor`, and reducing the coefficients modulo `r` commutes
with homology exactly when `H(d)` has no `r`-torsion (`LinearMap.bockstein_eq_zero_iff`).

The Bockstein map is additive, and semilinear in the reverse direction: `δ (σ s • x) = s • δ x`
(`LinearMap.bockstein_smul`). It is built from the mapping cone of multiplication by `r`, whose
homology is that of `q` (`LinearMap.homologyMap_comp_snd_bijective`).

## Main definitions

* `LinearMap.bockstein`: the Bockstein map `H(q) → H(d)`.

## Main results

* `LinearMap.bockstein_homologyπ`: the Bockstein map sends the class of `π b` to the class of `a`
  when `d b = r a`.
* `LinearMap.bockstein_smul`: it is semilinear along `σ` in the reverse direction.
* `LinearMap.exact_smul_homologyMap`: a class of `H(d)` reduces to zero exactly when it is
  divisible by `r`.
* `LinearMap.exact_homologyMap_bockstein`: a class of `H(q)` comes from `H(d)` exactly when its
  Bockstein vanishes.
* `LinearMap.exact_bockstein_smul`: the Bocksteins are exactly the classes killed by `r`.
* `LinearMap.bockstein_eq_zero_iff`: every class of `H(q)` comes from `H(d)` exactly when `r` acts
  injectively on `H(d)`.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press, 1994, Theorem 1.3.1 (the long exact homology sequence) and
  Theorem 3.6.2 (the universal coefficient theorem).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.E (Bockstein
  homomorphisms).
-/

public section

open Function

namespace LinearMap

variable {S T M P : Type*} [CommRing S] [Ring T] [AddCommGroup M] [Module S M]
  [AddCommGroup P] [Module T P] {σ : S →+* T} {d : M →ₗ[S] M} {q : P →ₗ[T] P}
  (hd : d ∘ₗ d = 0) (hq : q ∘ₗ q = 0) {r : S} (hr : IsSMulRegular M r)
  {π : M →ₛₗ[σ] P} (hπ : Surjective π) (hexact : Exact (r • · : M → M) π)
  (hπd : π ∘ₛₗ d = q ∘ₛₗ π)

/-! ### Multiplication by `r` as a chain map -/

section Lsmul

omit [CommRing S] in
/-- Multiplication by a scalar commutes with every linear endomorphism. -/
private theorem lsmul_comp_eq [CommSemiring S] {M : Type*} [AddCommMonoid M] [Module S M]
    (d : M →ₗ[S] M) (r : S) : lsmul S M r ∘ₗ d = d ∘ₗ lsmul S M r :=
  LinearMap.ext fun m ↦ by simp

include hπd in
private theorem apply_apply_eq_apply_apply (m : M) : π (d m) = q (π m) := congr($hπd m)

include hd in
private theorem apply_apply_eq_zero (m : M) : d (d m) = 0 := by simpa using congr($hd m)

include hexact in
private theorem exact_lsmul : Exact (lsmul S M r) π := fun m ↦
  (hexact m).trans (by simp only [Set.mem_range, lsmul_apply])

include hd hr in
/-- If `d b = r • a`, then `a` is a cycle: `r` acts injectively. -/
private theorem mem_ker_of_apply_eq_smul {a b : M} (hab : d b = r • a) : a ∈ ker d :=
  mem_ker.mpr <| apply_eq_zero_of_apply_eq (e' := d) (f := lsmul S M r) (f' := lsmul S M r) hd
    (lsmul_comp_eq d r) hr (by simpa only [lsmul_apply] using hab)

end Lsmul

/-! ### The Bockstein map -/

section Bockstein

include hd in
/-- The mapping cone of multiplication by `r` squares to zero. -/
private theorem mappingCone_lsmul_comp_self :
    mappingCone d d (lsmul S M r) ∘ₗ mappingCone d d (lsmul S M r) = 0 :=
  mappingCone_comp_self _ hd hd (lsmul_comp_eq d r)

/-- The homology of the mapping cone of multiplication by `r` is that of `q`, through
`(a, b) ↦ π b`. -/
private noncomputable def coneHomologyAddEquiv :
    (mappingCone d d (lsmul S M r)).homology (mappingCone_lsmul_comp_self hd) ≃+
      q.homology hq :=
  AddEquiv.ofBijective (homologyMap (π ∘ₛₗ snd S M M) (mappingCone_lsmul_comp_self hd) hq
      (comp_snd_comp_mappingCone (exact_lsmul hexact) hπd))
    (homologyMap_comp_snd_bijective hd hd hq (lsmul_comp_eq d r) hr hπ (exact_lsmul hexact) hπd)

/-- The first coordinate of a cycle of the mapping cone of multiplication by `r` is a cycle. -/
private theorem neg_fst_mem_ker (z : M × M) (hz : z ∈ ker (mappingCone d d (lsmul S M r))) :
    (-(fst S M M)) z ∈ ker d := by
  have h := congrArg Prod.fst (mem_ker.mp hz)
  simp only [mappingCone_apply, Prod.fst_zero, neg_eq_zero] at h
  simp [h]

/-- The map from the homology of the mapping cone of multiplication by `r` to the homology of `d`
sending the class of a cone cycle `(a, b)` to the class of `-a`. -/
private noncomputable def coneHomologyNegFst :
    (mappingCone d d (lsmul S M r)).homology (mappingCone_lsmul_comp_self hd) →ₗ[S]
      d.homology hd :=
  (mappingCone d d (lsmul S M r)).boundariesInKer.mapQ d.boundariesInKer
    ((-(fst S M M)).restrict neg_fst_mem_ker) <| by
    rintro z hz
    obtain ⟨⟨u, c⟩, hu⟩ := (mem_boundariesInKer _).mp hz
    refine (mem_boundariesInKer _).mpr ⟨u, ?_⟩
    have h := congrArg Prod.fst hu
    simp only [mappingCone_apply] at h
    simp [← h]

private theorem coneHomologyNegFst_mk (z : ker (mappingCone d d (lsmul S M r))) :
    coneHomologyNegFst hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(-(fst S M M)) z, neg_fst_mem_ker _ z.property⟩ :=
  (rfl)

/-- The **Bockstein map** `H(q) → H(d)` of the reduction `π` of `(M, d)` modulo a regular element
`r`: the class of `π b`, where `d b = r a`, goes to the class of `a`
(`LinearMap.bockstein_homologyπ`). It is the connecting map of the long exact homology sequence of
`0 → M --r--> M --π--> P → 0`. -/
noncomputable def bockstein : q.homology hq →+ d.homology hd :=
  (coneHomologyNegFst hd).toAddMonoidHom.comp
    (coneHomologyAddEquiv hd hq hr hπ hexact hπd).symm.toAddMonoidHom

/-- **The Bockstein map on classes.** If `d b = r a`, the Bockstein of the class of `π b` is the
class of `a`. -/
theorem bockstein_homologyπ {a b : M} (hab : d b = r • a) (hb : π b ∈ ker q) (ha : a ∈ ker d) :
    bockstein hd hq hr hπ hexact hπd (q.homologyπ hq ⟨π b, hb⟩) = d.homologyπ hd ⟨a, ha⟩ := by
  have hz : (-a, b) ∈ ker (mappingCone d d (lsmul S M r)) :=
    mem_ker_mappingCone_of_add_eq_zero hd (lsmul_comp_eq d r) hr (by simp [hab])
  have hsymm : (coneHomologyAddEquiv hd hq hr hπ hexact hπd).symm (q.homologyπ hq ⟨π b, hb⟩) =
      Submodule.Quotient.mk ⟨(-a, b), hz⟩ := by
    rw [AddEquiv.symm_apply_eq, coneHomologyAddEquiv, AddEquiv.ofBijective_apply, homologyMap_mk,
      homologyπ_apply]
    rfl
  rw [bockstein, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hsymm,
    LinearMap.toAddMonoidHom_coe, coneHomologyNegFst_mk, homologyπ_apply]
  exact congrArg _ (Subtype.ext (neg_neg a))

include hd hr hπ hexact hπd in
/-- Every class of `H(q)` is the class of some `π b`, and then `d b = r a` for a cycle `a`. -/
private theorem exists_homologyπ_eq (x : q.homology hq) :
    ∃ (a b : M) (_ : d b = r • a) (hb : π b ∈ ker q),
      q.homologyπ hq ⟨π b, hb⟩ = x ∧ a ∈ ker d := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := q.homologyπ_surjective hq x
  obtain ⟨b, rfl⟩ := hπ p
  obtain ⟨a, ha⟩ := (hexact (d b)).mp <| by
    rw [apply_apply_eq_apply_apply hπd, mem_ker.mp hp]
  exact ⟨a, b, ha.symm, hp, rfl, mem_ker_of_apply_eq_smul hd hr ha.symm⟩

/-- **The Bockstein map is semilinear in the reverse direction**: `δ (σ s • x) = s • δ x`. -/
theorem bockstein_smul (s : S) (x : q.homology hq) :
    bockstein hd hq hr hπ hexact hπd (σ s • x) = s • bockstein hd hq hr hπ hexact hπd x := by
  obtain ⟨a, b, hab, hb, rfl, ha⟩ := exists_homologyπ_eq hd hq hr hπ hexact hπd x
  have hsab : d (s • b) = r • s • a := by rw [map_smul, hab, smul_comm]
  have hsb : π (s • b) ∈ ker q := by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hb
  calc bockstein hd hq hr hπ hexact hπd (σ s • q.homologyπ hq ⟨π b, hb⟩)
      = bockstein hd hq hr hπ hexact hπd (q.homologyπ hq ⟨π (s • b), hsb⟩) := by
        rw [← map_smul]; congr 2; exact Subtype.ext (map_smulₛₗ π s b).symm
    _ = d.homologyπ hd ⟨s • a, Submodule.smul_mem _ _ ha⟩ :=
        bockstein_homologyπ _ _ _ _ _ _ hsab _ _
    _ = s • d.homologyπ hd ⟨a, ha⟩ := by rw [← map_smul, SetLike.mk_smul_mk]
    _ = s • bockstein hd hq hr hπ hexact hπd (q.homologyπ hq ⟨π b, hb⟩) := by
        rw [bockstein_homologyπ _ _ _ _ _ _ hab]

end Bockstein

/-! ### The exact triangle -/

section Exact

include hπd in
/-- The class in `H(q)` of the reduction of a cycle of `d`. -/
private theorem homologyMap_homologyπ (z : M) (hz : z ∈ ker d) :
    homologyMap π hd hq hπd (d.homologyπ hd ⟨z, hz⟩) =
      q.homologyπ hq ⟨π z, map_mem_ker_of_comp_eq π hπd hz⟩ := by
  rw [homologyπ_apply, homologyMap_mk, homologyπ_apply]

/-- Two cycles have the same class exactly when they differ by a boundary. -/
private theorem homologyπ_eq_homologyπ_iff {z z' : M} (hz : z ∈ ker d) (hz' : z' ∈ ker d) :
    d.homologyπ hd ⟨z, hz⟩ = d.homologyπ hd ⟨z', hz'⟩ ↔ z - z' ∈ range d := by
  rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff, Submodule.coe_sub]

/-- Multiplying the class of a cycle by a scalar multiplies the cycle. -/
private theorem smul_homologyπ (s : S) {a : M} (ha : a ∈ ker d) :
    s • d.homologyπ hd ⟨a, ha⟩ = d.homologyπ hd ⟨s • a, Submodule.smul_mem _ s ha⟩ := by
  rw [← map_smul, SetLike.mk_smul_mk]

include hr hπ hexact in
/-- **Exactness at the source of `π_*`.** A class of `H(d)` reduces to zero in `H(q)` exactly when
it is divisible by `r`: the kernel of `H(d) → H(q)` is `r H(d)`. -/
theorem exact_smul_homologyMap :
    Exact (r • · : d.homology hd → d.homology hd) (homologyMap π hd hq hπd) := by
  intro x
  obtain ⟨⟨z, hz⟩, rfl⟩ := d.homologyπ_surjective hd x
  rw [homologyMap_homologyπ, homologyπ_eq_zero_iff]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨b, rfl⟩ := hπ p
    obtain ⟨a, ha⟩ := (hexact (z - d b)).mp <| by
      rw [map_sub, apply_apply_eq_apply_apply hπd b, hp, sub_self]
    beta_reduce at ha
    have hda : a ∈ ker d := mem_ker.mpr <| IsSMulRegular.right_eq_zero_of_smul hr <| by
      rw [← map_smul, ha, map_sub, mem_ker.mp hz, apply_apply_eq_zero hd b, sub_zero]
    refine ⟨d.homologyπ hd ⟨a, hda⟩, ?_⟩
    beta_reduce
    rw [smul_homologyπ, homologyπ_eq_homologyπ_iff]
    exact ⟨-b, by simp [ha]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := d.homologyπ_surjective hd y
    beta_reduce at hy
    rw [smul_homologyπ, homologyπ_eq_homologyπ_iff] at hy
    obtain ⟨c, hc⟩ := hy
    refine ⟨π (-c), ?_⟩
    rw [← apply_apply_eq_apply_apply hπd (-c), map_neg, hc, neg_sub,
      map_sub, (hexact (r • a)).mpr ⟨a, rfl⟩, sub_zero]

/-- **Exactness at `H(q)`.** A class of `H(q)` comes from `H(d)` exactly when its Bockstein
vanishes. -/
theorem exact_homologyMap_bockstein :
    Exact (homologyMap π hd hq hπd) (bockstein hd hq hr hπ hexact hπd) := by
  intro x
  obtain ⟨a, b, hab, hb, rfl, ha⟩ := exists_homologyπ_eq hd hq hr hπ hexact hπd x
  rw [bockstein_homologyπ _ _ _ _ _ _ hab hb ha, homologyπ_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hbc : b - r • c ∈ ker d := by
      rw [mem_ker, map_sub, map_smul, hab, hc, sub_self]
    refine ⟨d.homologyπ hd ⟨b - r • c, hbc⟩, ?_⟩
    rw [homologyMap_homologyπ]
    congr 2
    rw [map_sub, (hexact (r • c)).mpr ⟨c, rfl⟩, sub_zero]
  · rintro ⟨y, hy⟩
    obtain ⟨⟨z, hz⟩, rfl⟩ := d.homologyπ_surjective hd y
    rw [homologyMap_homologyπ, homologyπ_apply, homologyπ_apply, Submodule.Quotient.eq,
      mem_boundariesInKer] at hy
    obtain ⟨p, hp⟩ := hy
    obtain ⟨c, rfl⟩ := hπ p
    obtain ⟨e, he⟩ := (hexact (z - b - d c)).mp <| by
      simp only [Submodule.coe_sub] at hp
      rw [map_sub, map_sub, apply_apply_eq_apply_apply hπd c, hp, sub_self]
    beta_reduce at he
    -- `r • d e = d (z - b - d c) = -(r • a)`, so `d (-e) = a` since `r` is regular.
    refine ⟨-e, hr ?_⟩
    beta_reduce
    rw [map_neg, smul_neg, ← map_smul, he, map_sub, map_sub, mem_ker.mp hz, hab,
      apply_apply_eq_zero hd c, sub_zero, zero_sub, neg_neg]

/-- **Exactness at the target of the Bockstein map.** The Bocksteins are exactly the classes of
`H(d)` killed by `r`. -/
theorem exact_bockstein_smul :
    Exact (bockstein hd hq hr hπ hexact hπd) (r • · : d.homology hd → d.homology hd) := by
  intro y
  obtain ⟨⟨a, ha⟩, rfl⟩ := d.homologyπ_surjective hd y
  beta_reduce
  rw [smul_homologyπ, homologyπ_eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hπb : π b ∈ ker q := by
      rw [mem_ker, ← apply_apply_eq_apply_apply hπd b, hb]
      exact (hexact _).mpr ⟨a, rfl⟩
    exact ⟨q.homologyπ hq ⟨π b, hπb⟩, bockstein_homologyπ _ _ _ _ _ _ hb _ _⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a', b, hab, hb, rfl, ha'⟩ := exists_homologyπ_eq hd hq hr hπ hexact hπd x
    rw [bockstein_homologyπ _ _ _ _ _ _ hab hb ha', homologyπ_eq_homologyπ_iff] at hx
    obtain ⟨c, hc⟩ := hx
    exact ⟨b - r • c, by rw [map_sub, map_smul, hab, hc, smul_sub, sub_sub_cancel]⟩

/-- **Reduction modulo `r` commutes with homology exactly when `H(d)` has no `r`-torsion.** The
Bockstein map vanishes, so that every class of `H(q)` comes from `H(d)`, exactly when `r` acts
injectively on `H(d)`. -/
theorem bockstein_eq_zero_iff :
    bockstein hd hq hr hπ hexact hπd = 0 ↔ IsSMulRegular (d.homology hd) r := by
  have h := exact_bockstein_smul hd hq hr hπ hexact hπd
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  refine ⟨fun h0 y hy ↦ ?_, fun hreg ↦ AddMonoidHom.ext fun x ↦ hreg _ ((h _).mpr ⟨x, rfl⟩)⟩
  obtain ⟨x, rfl⟩ := (h y).mp hy
  rw [h0, AddMonoidHom.zero_apply]

end Exact

end LinearMap
