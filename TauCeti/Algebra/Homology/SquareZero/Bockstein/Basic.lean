/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Quotient

/-!
# The connecting map of a short exact sequence of differential modules, and the Bockstein triangle

Let `0 → M --f--> N --π--> P → 0` be a short exact sequence of modules with square-zero
endomorphisms `d`, `e` and `q` that `f` and `π` intertwine. The map `π` is allowed to be semilinear
along a ring homomorphism `σ : S →+* T`, so that it may change the coefficient ring. The
**connecting map** `δ : H(q) → H(d)` (`LinearMap.homologyδ`) sends the class of `π b`, where
`e b = f a`, to the class of `a` (`LinearMap.homologyδ_homologyπ`). Together with the maps `f_*`
and `π_*` induced on homology, it forms an exact triangle

`H(d) --f_*--> H(e) --π_*--> H(q) --δ--> H(d) --f_*--> H(e)`

(`LinearMap.exact_homologyMap_homologyMap`, `LinearMap.exact_homologyMap_homologyδ` and
`LinearMap.exact_homologyδ_homologyMap`). This is the long exact homology sequence, for modules
without grading, where it closes up into a triangle; for complexes in an abelian category it is
Mathlib's `HomologicalComplex.HomologySequence`. Here the maps are explicit on classes of elements
and `π` may change the coefficient ring. The connecting map is built from the mapping cone of `f`,
whose homology is that of `q` (`LinearMap.homologyMap_comp_snd_bijective`).

The main case is the reduction modulo an element `r : S` of a commutative ring acting injectively
on `M`, where `f` is multiplication by `r` and `π` is a surjection whose kernel is `r M`. For
instance `P = M ⧸ r M`; or, for a free module over a group ring and an element `r` generating the
kernel of the augmentation, the chains with coefficients reduced along the augmentation. The
homology of `q` is in general not the reduction of the homology of `d` modulo `r`. The connecting
map is then the **Bockstein map** (`LinearMap.bockstein`), and the triangle reads

`H(d) --r--> H(d) --π_*--> H(q) --δ--> H(d) --r--> H(d)`

(`LinearMap.exact_smul_homologyMap`, `LinearMap.exact_homologyMap_bockstein` and
`LinearMap.exact_bockstein_smul`). Equivalently, there is a short exact sequence

`0 → H(d) ⧸ r H(d) → H(q) → H(d)[r] → 0`,

the universal coefficient sequence for the change of coefficients from `S` to `S ⧸ (r)`. When `r`
is moreover regular on `S`, the cokernel `H(d) ⧸ r H(d)` is `S ⧸ (r) ⊗_S H(d)`
(`TensorProduct.quotTensorEquivQuotSMul`) and the `r`-torsion `H(d)[r]` is
`Tor₁^S(H(d), S ⧸ (r))` (`ModuleCat.torOneQuotientSpanSingletonIso`). So the classes of `H(q)` which
do not come from `H(d)` are measured by `Tor`, and reducing the coefficients modulo `r` commutes
with homology exactly when `H(d)` has no `r`-torsion (`LinearMap.bockstein_eq_zero_iff`).

The connecting map is additive, and semilinear in the reverse direction: `δ (σ s • x) = s • δ x`
(`LinearMap.homologyδ_smul` and `LinearMap.bockstein_smul`).

## Main definitions

* `LinearMap.homologyδ`: the connecting map `H(q) → H(d)`.
* `LinearMap.bockstein`: the Bockstein map `H(q) → H(d)`, the connecting map of the reduction
  modulo a regular element `r`.

## Main results

* `LinearMap.homologyδ_homologyπ`: the connecting map sends the class of `π b` to the class of `a`
  when `e b = f a`.
* `LinearMap.homologyδ_smul`: it is semilinear along `σ` in the reverse direction.
* `LinearMap.exact_homologyMap_homologyMap`, `LinearMap.exact_homologyMap_homologyδ` and
  `LinearMap.exact_homologyδ_homologyMap`: the long exact homology sequence.
* `LinearMap.homologyδ_eq_zero_iff`: the connecting map vanishes exactly when `f_*` is injective.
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
* `LinearMap.homologyMap_surjective_iff_isSMulRegular`: the same, stated as surjectivity of
  `H(d) → H(q)`.

For a fixed cycle and a lift, `LinearMap.homologyδ_homologyMap_eq_add` computes the
correction from an individual corrected lift. It requires no operator on the middle module.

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

/-! ### The connecting map of a short exact sequence of differential modules -/

section Connecting

variable {S T M N P : Type*} [Ring S] [Ring T] [AddCommGroup M] [Module S M] [AddCommGroup N]
  [Module S N] [AddCommGroup P] [Module T P] {σ : S →+* T}
  {d : M →ₗ[S] M} {e : N →ₗ[S] N} {q : P →ₗ[T] P}
  (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hq : q ∘ₗ q = 0)
  {f : M →ₗ[S] N} (hf : f ∘ₗ d = e ∘ₗ f) (hinj : Injective f)
  {π : N →ₛₗ[σ] P} (hπ : Surjective π) (hexact : Exact f π) (hπe : π ∘ₛₗ e = q ∘ₛₗ π)

/-- The homology of the mapping cone of `f` is that of `q`, through `(a, b) ↦ π b`. -/
private noncomputable def coneHomologyAddEquiv :
    (mappingCone d e f).homology (mappingCone_comp_self f hd he hf) ≃+ q.homology hq :=
  AddEquiv.ofBijective (homologyMap (π ∘ₛₗ snd S M N) (mappingCone_comp_self f hd he hf) hq
      (comp_snd_comp_mappingCone hexact hπe))
    (homologyMap_comp_snd_bijective hd he hq hf hinj hπ hexact hπe)

/-- The equivalence `coneHomologyAddEquiv` sends the class of a cone cycle `(a, b)` to the class of
`π b`. -/
private theorem coneHomologyAddEquiv_homologyπ {a : M} {b : N}
    (hz : (a, b) ∈ ker (mappingCone d e f)) (hb : π b ∈ ker q) :
    coneHomologyAddEquiv hd he hq hf hinj hπ hexact hπe
        ((mappingCone d e f).homologyπ (mappingCone_comp_self f hd he hf) ⟨(a, b), hz⟩) =
      q.homologyπ hq ⟨π b, hb⟩ :=
  homologyMap_homologyπ _ _ _ _ hz

/-- The first coordinate of a cycle of the mapping cone of `f` is a cycle. -/
private theorem neg_fst_mem_ker (z : M × N) (hz : z ∈ ker (mappingCone d e f)) :
    (-(fst S M N)) z ∈ ker d := by
  have h := congrArg Prod.fst (mem_ker.mp hz)
  simp only [mappingCone_apply, Prod.fst_zero, neg_eq_zero] at h
  simp [h]

/-- The map from the homology of the mapping cone of `f` to the homology of `d` sending the class
of a cone cycle `(a, b)` to the class of `-a`. -/
private noncomputable def coneHomologyNegFst :
    (mappingCone d e f).homology (mappingCone_comp_self f hd he hf) →ₗ[S] d.homology hd :=
  (mappingCone d e f).boundariesInKer.mapQ d.boundariesInKer
    ((-(fst S M N)).restrict neg_fst_mem_ker) <| by
    rintro z hz
    obtain ⟨⟨u, c⟩, hu⟩ := (mem_boundariesInKer _).mp hz
    refine (mem_boundariesInKer _).mpr ⟨u, ?_⟩
    have h := congrArg Prod.fst hu
    simp only [mappingCone_apply] at h
    simp [← h]

private theorem coneHomologyNegFst_mk (z : ker (mappingCone d e f)) :
    coneHomologyNegFst hd he hf (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(-(fst S M N)) z, neg_fst_mem_ker _ z.property⟩ :=
  Submodule.mapQ_apply _ _ _ _

/-- The **connecting map** `H(q) → H(d)` of a short exact sequence `0 → M --f--> N --π--> P → 0` of
differential modules: the class of `π b`, where `e b = f a`, goes to the class of `a`
(`LinearMap.homologyδ_homologyπ`). The map `π` may be semilinear. -/
noncomputable def homologyδ : q.homology hq →+ d.homology hd :=
  (coneHomologyNegFst hd he hf).toAddMonoidHom.comp
    (coneHomologyAddEquiv hd he hq hf hinj hπ hexact hπe).symm.toAddMonoidHom

/-- **The connecting map on classes.** If `e b = f a`, the connecting map sends the class of `π b`
to the class of `a`. -/
theorem homologyδ_homologyπ {a : M} {b : N} (hab : e b = f a) (hb : π b ∈ ker q)
    (ha : a ∈ ker d) :
    homologyδ hd he hq hf hinj hπ hexact hπe (q.homologyπ hq ⟨π b, hb⟩) =
      d.homologyπ hd ⟨a, ha⟩ := by
  have hz : (-a, b) ∈ ker (mappingCone d e f) :=
    mem_ker_mappingCone_of_add_eq_zero he hf hinj (by simp [hab])
  simp [homologyδ, ← coneHomologyAddEquiv_homologyπ hd he hq hf hinj hπ hexact hπe hz hb,
    coneHomologyNegFst_mk]

include he hf hinj hπ hexact hπe in
/-- Every class of `H(q)` is the class of some `π b`, and then `e b = f a` for a cycle `a`. -/
private theorem exists_homologyπ_eq (x : q.homology hq) :
    ∃ (a : M) (b : N) (_ : e b = f a) (hb : π b ∈ ker q),
      q.homologyπ hq ⟨π b, hb⟩ = x ∧ a ∈ ker d := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := q.homologyπ_surjective hq x
  obtain ⟨b, rfl⟩ := hπ p
  obtain ⟨a, ha⟩ := (hexact (e b)).mp <| by
    rw [← comp_apply, hπe, comp_apply, mem_ker.mp hp]
  exact ⟨a, b, ha.symm, hp, rfl, mem_ker.mpr (apply_eq_zero_of_apply_eq he hf hinj ha.symm)⟩

/-- **The connecting map is semilinear in the reverse direction**: `δ (σ s • x) = s • δ x`. -/
theorem homologyδ_smul (s : S) (x : q.homology hq) :
    homologyδ hd he hq hf hinj hπ hexact hπe (σ s • x) =
      s • homologyδ hd he hq hf hinj hπ hexact hπe x := by
  obtain ⟨a, b, hab, hb, rfl, ha⟩ := exists_homologyπ_eq he hq hf hinj hπ hexact hπe x
  have hsab : e (s • b) = f (s • a) := by rw [map_smul, hab, map_smul]
  have hsb : π (s • b) ∈ ker q := by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hb
  calc homologyδ hd he hq hf hinj hπ hexact hπe (σ s • q.homologyπ hq ⟨π b, hb⟩)
      = homologyδ hd he hq hf hinj hπ hexact hπe (q.homologyπ hq ⟨π (s • b), hsb⟩) := by
        rw [← map_smul]; congr 2; exact Subtype.ext (map_smulₛₗ π s b).symm
    _ = d.homologyπ hd ⟨s • a, Submodule.smul_mem _ _ ha⟩ :=
        homologyδ_homologyπ _ _ _ _ _ _ _ _ hsab hsb (Submodule.smul_mem _ _ ha)
    _ = s • homologyδ hd he hq hf hinj hπ hexact hπe (q.homologyπ hq ⟨π b, hb⟩) := by
        rw [homologyδ_homologyπ _ _ _ _ _ _ _ _ hab hb ha, smul_homologyπ]

include hinj hπ hexact in
/-- **Exactness at `H(N)`.** A class of `H(e)` maps to zero in `H(q)` exactly when it comes from
`H(d)`. -/
theorem exact_homologyMap_homologyMap :
    Exact (homologyMap f hd he hf) (homologyMap π he hq hπe) := by
  intro x
  obtain ⟨⟨z, hz⟩, rfl⟩ := e.homologyπ_surjective he x
  rw [homologyMap_homologyπ, homologyπ_eq_zero_iff]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨b, rfl⟩ := hπ p
    obtain ⟨a, ha⟩ := (hexact (z - e b)).mp <| by
      rw [map_sub, ← comp_apply, hπe, comp_apply, hp, sub_self]
    have hda : a ∈ ker d := mem_ker.mpr <| hinj <| by
      simp [← comp_apply f d, hf, ha, mem_ker.mp hz, (congr($he b) : e (e b) = 0)]
    refine ⟨d.homologyπ hd ⟨a, hda⟩, ?_⟩
    rw [homologyMap_homologyπ, homologyπ_eq_homologyπ_iff]
    exact ⟨-b, by simp [ha]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := d.homologyπ_surjective hd y
    rw [homologyMap_homologyπ, homologyπ_eq_homologyπ_iff] at hy
    obtain ⟨c, hc⟩ := hy
    -- `q (π (-c)) = π (e (-c)) = π (z - f a) = π z`, since `π (f a) = 0`.
    refine ⟨π (-c), ?_⟩
    rw [← (congr($hπe (-c)) : π (e (-c)) = q (π (-c))), map_neg, hc, neg_sub, map_sub,
      (hexact (f a)).mpr ⟨a, rfl⟩, sub_zero]

/-- **Exactness at `H(q)`.** A class of `H(q)` comes from `H(e)` exactly when its image under the
connecting map vanishes. -/
theorem exact_homologyMap_homologyδ :
    Exact (homologyMap π he hq hπe) (homologyδ hd he hq hf hinj hπ hexact hπe) := by
  intro x
  obtain ⟨a, b, hab, hb, rfl, ha⟩ := exists_homologyπ_eq he hq hf hinj hπ hexact hπe x
  rw [homologyδ_homologyπ _ _ _ _ _ _ _ _ hab hb ha, homologyπ_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hbc : b - f c ∈ ker e := by
      rw [mem_ker, map_sub, ← comp_apply e f, ← hf, comp_apply, hab, hc, sub_self]
    refine ⟨e.homologyπ he ⟨b - f c, hbc⟩, ?_⟩
    rw [homologyMap_homologyπ]
    congr 2
    rw [map_sub, (hexact (f c)).mpr ⟨c, rfl⟩, sub_zero]
  · rintro ⟨y, hy⟩
    obtain ⟨⟨z, hz⟩, rfl⟩ := e.homologyπ_surjective he y
    rw [homologyMap_homologyπ, homologyπ_eq_homologyπ_iff] at hy
    obtain ⟨p, hp⟩ := hy
    obtain ⟨c, rfl⟩ := hπ p
    obtain ⟨u, hu⟩ := (hexact (z - b - e c)).mp <| by
      rw [map_sub, map_sub, ← comp_apply π e, hπe, comp_apply, hp, sub_self]
    -- `f (d u) = e (z - b - e c) = -(f a)`, so `d (-u) = a` since `f` is injective.
    refine ⟨-u, hinj ?_⟩
    simp [← comp_apply f d, hf, hu, mem_ker.mp hz, hab, (congr($he c) : e (e c) = 0)]

/-- **Exactness at `H(d)`.** The images of the connecting map are exactly the classes of `H(d)`
that `f` sends to zero in `H(e)`. -/
theorem exact_homologyδ_homologyMap :
    Exact (homologyδ hd he hq hf hinj hπ hexact hπe) (homologyMap f hd he hf) := by
  intro y
  obtain ⟨⟨a, ha⟩, rfl⟩ := d.homologyπ_surjective hd y
  rw [homologyMap_homologyπ, homologyπ_eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hπb : π b ∈ ker q := by
      rw [mem_ker, ← comp_apply q π, ← hπe, comp_apply, hb]
      exact (hexact _).mpr ⟨a, rfl⟩
    exact ⟨q.homologyπ hq ⟨π b, hπb⟩, homologyδ_homologyπ _ _ _ _ _ _ _ _ hb _ _⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a', b, hab, hb, rfl, ha'⟩ := exists_homologyπ_eq he hq hf hinj hπ hexact hπe x
    rw [homologyδ_homologyπ _ _ _ _ _ _ _ _ hab hb ha', homologyπ_eq_homologyπ_iff] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨b - f c, ?_⟩
    rw [map_sub, ← comp_apply e f, ← hf, comp_apply, hab, hc, map_sub, sub_sub_cancel]

/-- **The connecting map vanishes exactly when `f` is injective on homology.** -/
theorem homologyδ_eq_zero_iff :
    homologyδ hd he hq hf hinj hπ hexact hπe = 0 ↔ Injective (homologyMap f hd he hf) := by
  have h := exact_homologyδ_homologyMap hd he hq hf hinj hπ hexact hπe
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h0 y hy ↦ ?_, fun hreg ↦ AddMonoidHom.ext fun x ↦ hreg _ ((h _).mpr ⟨x, rfl⟩)⟩
  obtain ⟨x, rfl⟩ := (h y).mp hy
  rw [h0, zero_apply]

/-- Let `u` and `v` be chain maps between the outer terms of two short exact sequences. For a fixed
cycle `z`, an individual corrected lift of `v z` in the second sequence gives the defect `c` of
naturality of the connecting maps. For `c = 0` the connecting maps commute with `u` and `v` on the
class of `z`. Compare the graded formula
`ShortExact.homologyπ_homologyMap_comp_δ_of_defect`.
This gives the connecting-map step of the Katz–Oda Leibniz rule once wedging with the
differential of a base function is shown to satisfy `hlift`. For the motivating filtration
see Katz–Oda (1968), §2, (8)–(10). -/
theorem homologyδ_homologyMap_eq_add {S' T' M' N' P' : Type*} [Ring S'] [Ring T']
    [AddCommGroup M'] [Module S' M'] [AddCommGroup N'] [Module S' N'] [AddCommGroup P']
    [Module T' P'] {σ' : S' →+* T'} {d' : M' →ₗ[S'] M'} {e' : N' →ₗ[S'] N'} {q' : P' →ₗ[T'] P'}
    (hd' : d' ∘ₗ d' = 0) (he' : e' ∘ₗ e' = 0) (hq' : q' ∘ₗ q' = 0)
    {f' : M' →ₗ[S'] N'} (hf' : f' ∘ₗ d' = e' ∘ₗ f') (hinj' : Injective f')
    {π' : N' →ₛₗ[σ'] P'} (hπ' : Surjective π') (hexact' : Exact f' π')
    (hπe' : π' ∘ₛₗ e' = q' ∘ₛₗ π') {ρ : S →+* S'} {τ : T →+* T'}
    (u : M →ₛₗ[ρ] M') (hu : u ∘ₛₗ d = d' ∘ₛₗ u)
    (v : P →ₛₗ[τ] P') (hv : v ∘ₛₗ q = q' ∘ₛₗ v) (z : ker q) (c : ker d')
    (hlift : ∃ (a : M) (b : N) (b' : N'), π b = z.val ∧ e b = f a ∧
      π' b' = v z.val ∧ e' b' = f' (u a + c.val)) :
    homologyδ hd' he' hq' hf' hinj' hπ' hexact' hπe' (homologyMap v hq hq' hv (q.homologyπ hq z)) =
      homologyMap u hd hd' hu (homologyδ hd he hq hf hinj hπ hexact hπe (q.homologyπ hq z)) +
        d'.homologyπ hd' c := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨a, b, b', rfl, ha, hb', hab'⟩ := hlift
  have hda : a ∈ ker d := mem_ker.mpr (apply_eq_zero_of_apply_eq he hf hinj ha)
  have hz' : π' b' ∈ ker q' := hb'.symm ▸ map_mem_ker_of_comp_eq v hv hz
  have hua := map_mem_ker_of_comp_eq u hu hda
  rw [homologyMap_homologyπ, homologyδ_homologyπ _ _ _ _ _ _ _ _ ha hz hda,
    homologyMap_homologyπ, ← map_add]
  have h := homologyδ_homologyπ hd' he' hq' hf' hinj' hπ' hexact' hπe' hab' hz'
    (add_mem hua c.property)
  exact (congrArg (homologyδ hd' he' hq' hf' hinj' hπ' hexact' hπe' ∘ q'.homologyπ hq')
    (Subtype.ext hb'.symm)).trans h

end Connecting

/-! ### The Bockstein map -/

section Bockstein

variable {S T M P : Type*} [CommRing S] [Ring T] [AddCommGroup M] [Module S M]
  [AddCommGroup P] [Module T P] {σ : S →+* T} {d : M →ₗ[S] M} {q : P →ₗ[T] P}
  (hd : d ∘ₗ d = 0) (hq : q ∘ₗ q = 0) {r : S} (hr : IsSMulRegular M r)
  {π : M →ₛₗ[σ] P} (hπ : Surjective π) (hexact : Exact (r • · : M → M) π)
  (hπd : π ∘ₛₗ d = q ∘ₛₗ π)

/-- The **Bockstein map** `H(q) → H(d)` of the reduction `π` of `(M, d)` modulo a regular element
`r`: the class of `π b`, where `d b = r a`, goes to the class of `a`
(`LinearMap.bockstein_homologyπ`). It is the connecting map `LinearMap.homologyδ` of
`0 → M --r--> M --π--> P → 0`. -/
noncomputable def bockstein : q.homology hq →+ d.homology hd :=
  homologyδ hd hd hq (lsmul_comp_comm d r) hr hπ hexact hπd

/-- **The Bockstein map on classes.** If `d b = r a`, the Bockstein of the class of `π b` is the
class of `a`. -/
theorem bockstein_homologyπ {a b : M} (hab : d b = r • a) (hb : π b ∈ ker q) (ha : a ∈ ker d) :
    bockstein hd hq hr hπ hexact hπd (q.homologyπ hq ⟨π b, hb⟩) = d.homologyπ hd ⟨a, ha⟩ :=
  homologyδ_homologyπ _ _ _ _ _ _ _ _ hab hb ha

/-- **The Bockstein map is semilinear in the reverse direction**: `δ (σ s • x) = s • δ x`. -/
theorem bockstein_smul (s : S) (x : q.homology hq) :
    bockstein hd hq hr hπ hexact hπd (σ s • x) = s • bockstein hd hq hr hπ hexact hπd x :=
  homologyδ_smul _ _ _ _ _ _ _ _ s x

/-- Multiplication by `r` on `H(d)` is the map induced by multiplication by `r` on chains. -/
private theorem coe_homologyMap_lsmul :
    ⇑(homologyMap (lsmul S M r) hd hd (lsmul_comp_comm d r)) =
      (r • · : d.homology hd → d.homology hd) :=
  funext fun x ↦ by rw [homologyMap_lsmul, lsmul_apply]

include hr hπ hexact in
/-- **Exactness at the source of `π_*`.** A class of `H(d)` reduces to zero in `H(q)` exactly when
it is divisible by `r`: the kernel of `H(d) → H(q)` is `r H(d)`. -/
theorem exact_smul_homologyMap :
    Exact (r • · : d.homology hd → d.homology hd) (homologyMap π hd hq hπd) :=
  coe_homologyMap_lsmul hd (r := r) ▸
    exact_homologyMap_homologyMap hd hd hq (lsmul_comp_comm d r) hr hπ hexact hπd

/-- **Exactness at `H(q)`.** A class of `H(q)` comes from `H(d)` exactly when its Bockstein
vanishes. -/
theorem exact_homologyMap_bockstein :
    Exact (homologyMap π hd hq hπd) (bockstein hd hq hr hπ hexact hπd) :=
  exact_homologyMap_homologyδ _ _ _ _ _ _ _ _

/-- **Exactness at the target of the Bockstein map.** The Bocksteins are exactly the classes of
`H(d)` killed by `r`. -/
theorem exact_bockstein_smul :
    Exact (bockstein hd hq hr hπ hexact hπd) (r • · : d.homology hd → d.homology hd) :=
  coe_homologyMap_lsmul hd (r := r) ▸ exact_homologyδ_homologyMap _ _ _ _ _ _ _ _

/-- **Reduction modulo `r` commutes with homology exactly when `H(d)` has no `r`-torsion.** The
Bockstein map vanishes, so that every class of `H(q)` comes from `H(d)`, exactly when `r` acts
injectively on `H(d)`. -/
theorem bockstein_eq_zero_iff :
    bockstein hd hq hr hπ hexact hπd = 0 ↔ IsSMulRegular (d.homology hd) r :=
  (homologyδ_eq_zero_iff _ _ _ _ _ _ _ _).trans <| by
    rw [coe_homologyMap_lsmul]
    -- `IsSMulRegular (d.homology hd) r` is by definition the injectivity of `r • ·`.
    exact .rfl

include hr hπ hexact in
/-- **`H(d) → H(q)` is onto exactly when `H(d)` has no `r`-torsion**: by exactness at `H(q)`, the
reduction map on homology is onto exactly when the Bockstein map vanishes. -/
theorem homologyMap_surjective_iff_isSMulRegular :
    Surjective (homologyMap π hd hq hπd) ↔ IsSMulRegular (d.homology hd) r := by
  have h := exact_homologyMap_bockstein hd hq hr hπ hexact hπd
  rw [← bockstein_eq_zero_iff hd hq hr hπ hexact hπd]
  exact ⟨fun hs ↦ AddMonoidHom.ext fun x ↦ (h x).mpr (hs x), fun h0 x ↦ (h x).mp (by rw [h0]; rfl)⟩

end Bockstein

end LinearMap
