/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.NoncommPiCoprod.Basic

/-!
# Power classes of a commutative group under equivalences

The group of `n`-th power classes of a commutative group `G` is the quotient
`G ⧸ (powMonoidHom n).range`, the spelling `Mathlib.RingTheory.DedekindDomain.SelmerGroup` uses.
This file transports that quotient along a multiplicative equivalence of arbitrary commutative
groups, not only groups of units. For units of commutative monoids, Mathlib's `Units.ModPow`
(`Mathlib.GroupTheory.QuotientGroup.UnitsModPow`) provides the same quotient together with
`Units.ModPow.congr` and the product decomposition `Units.ModPow.piEquiv`.

## Main definitions

* `QuotientGroup.congrRangePowMonoidHom`: an equivalence `G ≃* H` induces
  `G ⧸ (powMonoidHom n).range ≃* H ⧸ (powMonoidHom n).range`.

## Main results

* `QuotientGroup.congrRangePowMonoidHom_refl`, `QuotientGroup.congrRangePowMonoidHom_trans`: the
  induced equivalence of power classes sends the identity to the identity and composites to
  composites.
* `QuotientGroup.pow_eq_one_quotient_range_powMonoidHom`: every `n`-th power class is killed by
  `n`.
* `QuotientGroup.exists_out_mk_subgroupOf_range_powMonoidHom_eq_mul_pow`: a chosen representative
  modulo `H ∩ Gⁿ` of an element `x ∈ H` differs from `x` in `G` by an `n`-th power.
* `QuotientGroup.mk_eq_mk_zpowers_iff`: two elements represent the same class modulo a normal
  cyclic subgroup `Subgroup.zpowers q` iff they differ by an integer power of `q`.
* `QuotientGroup.finite_ker_powMonoidHom_quotient_zpowers` and
  `QuotientGroup.finite_preimage_powMonoidHom_quotient_zpowers`: when `{u : G | u ^ n = 1}` is
  finite, every fibre of `x ↦ x ^ n` on `G ⧸ Subgroup.zpowers q` is finite.

`QuotientGroup.exists_monoidHom_subgroupOf_range_powMonoidHom_apply_mk_eq` says when prescribed
values on finitely many elements define a character of the group they generate, modulo `n`-th
powers.

## Provenance

`QuotientGroup.congrRangePowMonoidHom` is adapted, with the author's proof, from Michael Stoll's
`EllipticCurves` project (`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, commit
`66889eada51a`), `EllipticCurves/Mathlib/Basic.lean`, section `modPow`, where it is stated for
the source's `Units.modPow` abbreviation.
`QuotientGroup.pow_eq_one_quotient_range_powMonoidHom`,
`QuotientGroup.congrRangePowMonoidHom_refl` and `QuotientGroup.congrRangePowMonoidHom_trans` are
not from the source.
-/

public section

namespace QuotientGroup

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- A multiplicative equivalence of commutative groups induces one on the quotients by the
subgroups of `n`-th powers. -/
def congrRangePowMonoidHom (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e (e.map_range_powMonoidHom n)

@[simp]
lemma congrRangePowMonoidHom_mk (e : G ≃* H) (n : ℕ) (g : G) :
    congrRangePowMonoidHom e n (QuotientGroup.mk g) = QuotientGroup.mk (e g) :=
  (rfl)

/-- The inverse of `congrRangePowMonoidHom e n` is induced by the inverse of `e`. -/
@[simp]
lemma congrRangePowMonoidHom_symm (e : G ≃* H) (n : ℕ) :
    (congrRangePowMonoidHom e n).symm = congrRangePowMonoidHom e.symm n := by
  rw [congrRangePowMonoidHom, QuotientGroup.congr_symm, congrRangePowMonoidHom]

/-- The identity equivalence induces the identity on power classes. -/
@[simp]
lemma congrRangePowMonoidHom_refl (n : ℕ) :
    congrRangePowMonoidHom (MulEquiv.refl G) n = MulEquiv.refl _ :=
  MulEquiv.ext fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g => rw [congrRangePowMonoidHom_mk, MulEquiv.refl_apply, MulEquiv.refl_apply]

/-- The equivalence of power classes induced by a composite is the composite of the induced
equivalences. -/
lemma congrRangePowMonoidHom_trans {I : Type*} [CommGroup I] (e : G ≃* H) (e' : H ≃* I) (n : ℕ) :
    congrRangePowMonoidHom (e.trans e') n =
      (congrRangePowMonoidHom e n).trans (congrRangePowMonoidHom e' n) :=
  MulEquiv.ext fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g => rw [MulEquiv.trans_apply, congrRangePowMonoidHom_mk, congrRangePowMonoidHom_mk,
        congrRangePowMonoidHom_mk, MulEquiv.trans_apply]

/-- Every class modulo the subgroup of `n`-th powers is killed by `n`. -/
@[simp]
theorem pow_eq_one_quotient_range_powMonoidHom (n : ℕ)
    (x : G ⧸ (powMonoidHom n : G →* G).range) :
    x ^ n = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨g, rfl⟩

/-- For a subgroup `H` of a commutative group `G` and `x ∈ H`, the chosen representative
`(QuotientGroup.mk x).out` modulo `H ∩ Gⁿ` differs from `x` in `G` by an `n`-th power. -/
theorem exists_out_mk_subgroupOf_range_powMonoidHom_eq_mul_pow (H : Subgroup G) (n : ℕ) (x : H) :
    ∃ z : G,
      ((QuotientGroup.mk (s := (powMonoidHom n : G →* G).range.subgroupOf H) x).out : G) =
        (x : G) * z ^ n := by
  obtain ⟨⟨y, hy⟩, hout⟩ :=
    QuotientGroup.mk_out_eq_mul ((powMonoidHom n : G →* G).range.subgroupOf H) x
  obtain ⟨z, hz⟩ := hy
  have hyz : (y : G) = z ^ n := hz.symm
  exact ⟨z, (congrArg Subtype.val hout).trans (by simp [hyz])⟩

/-- Two elements represent the same class modulo a normal cyclic subgroup `Subgroup.zpowers q`
if and only if they differ by an integer power of `q`. -/
theorem mk_eq_mk_zpowers_iff {G : Type*} [Group G] {q x y : G} [(Subgroup.zpowers q).Normal] :
    QuotientGroup.mk (s := Subgroup.zpowers q) x = QuotientGroup.mk y ↔
      ∃ k : ℤ, x = q ^ k * y := by
  rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_zpowers_iff]
  exact exists_congr fun k ↦
    ⟨fun h ↦ by rw [h, div_mul_cancel], fun h ↦ by rw [h, mul_div_cancel_right]⟩

/-- If `{u : G | u ^ n = 1}` is finite, then `{x : G ⧸ Subgroup.zpowers q | x ^ n = 1}`
is finite. -/
theorem finite_ker_powMonoidHom_quotient_zpowers (q : G) {n : ℕ}
    (hfin : {u : G | u ^ n = 1}.Finite) :
    {x : G ⧸ Subgroup.zpowers q | x ^ n = 1}.Finite := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : Finite G := Set.finite_univ_iff.mp (by simpa using hfin)
    have : Finite (G ⧸ Subgroup.zpowers q) := Finite.of_surjective _ QuotientGroup.mk_surjective
    exact Set.toFinite _
  · let K := Subgroup.zpowers q
    let H := (Subgroup.zpowers (q ^ (n : ℤ))).subgroupOf K
    have hidx : H.index ≠ 0 := by
      have hrel : H.index = (n : ℤ).gcd (orderOf q) := Subgroup.relIndex_zpowers_zpow q (n : ℤ)
      rw [hrel]
      intro hgcd
      simp [hn] at hgcd
    have hfinQuot : Finite (K ⧸ H) := Subgroup.index_ne_zero_iff_finite.mp hidx
    have hker : ((powMonoidHom (α := G) n).ker : Set G) = {u : G | u ^ n = 1} := by
      ext u
      simp [MonoidHom.mem_ker]
    have : Finite (powMonoidHom (α := G) n).ker := (hker ▸ hfin).to_subtype
    have hunion : (⋃ c : K ⧸ H, {v : G | v ^ n = (c.out : G)}).Finite :=
      Set.finite_iUnion fun c ↦ by
        simpa only [powMonoidHom_apply] using
          Set.finite_coe_iff.mp ((powMonoidHom (α := G) n).finite_fiber (c.out : G))
    refine (hunion.image (QuotientGroup.mk (s := K))).subset ?_
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    have huK : u ^ n ∈ K := by
      rwa [Set.mem_ofPred_eq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx
    let c : K ⧸ H := QuotientGroup.mk ⟨u ^ n, huK⟩
    have hdiv : (⟨u ^ n, huK⟩ / c.out : K) ∈ H :=
      QuotientGroup.eq_iff_div_mem.mp (Quotient.out_eq c).symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.mem_subgroupOf.mp hdiv)
    refine ⟨u * q ^ (-k), Set.mem_iUnion.mpr ⟨c, ?_⟩, ?_⟩
    · rw [Set.mem_ofPred_eq]
      calc
        (u * q ^ (-k)) ^ n = u ^ n * (q ^ (n : ℤ)) ^ (-k) := by
          rw [mul_pow, ← zpow_natCast (q ^ (-k)), ← zpow_mul, mul_comm (-k), zpow_mul]
        _ = u ^ n * (u ^ n / (c.out : G))⁻¹ := by rw [zpow_neg, hk, Subgroup.coe_div]
        _ = (c.out : G) := by rw [inv_div, mul_div_cancel]
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
        (QuotientGroup.eq_one_iff (x := q)).mpr (Subgroup.mem_zpowers q), one_zpow, mul_one]

/-- If `{u : G | u ^ n = 1}` is finite, then every fibre of `x ↦ x ^ n` on
`G ⧸ Subgroup.zpowers q` is finite. -/
theorem finite_preimage_powMonoidHom_quotient_zpowers (q : G) {n : ℕ}
    (hfin : {u : G | u ^ n = 1}.Finite) (w : G ⧸ Subgroup.zpowers q) :
    {x : G ⧸ Subgroup.zpowers q | x ^ n = w}.Finite := by
  have hker : ((powMonoidHom (α := G ⧸ Subgroup.zpowers q) n).ker : Set _) =
      {x : G ⧸ Subgroup.zpowers q | x ^ n = 1} := by
    ext x
    simp [MonoidHom.mem_ker]
  have : Finite (powMonoidHom (α := G ⧸ Subgroup.zpowers q) n).ker :=
    (hker ▸ finite_ker_powMonoidHom_quotient_zpowers q hfin).to_subtype
  simpa only [powMonoidHom_apply] using
    Set.finite_coe_iff.mp ((powMonoidHom (α := G ⧸ Subgroup.zpowers q) n).finite_fiber w)

/-- Let `u i` be finitely many elements of a commutative group `G`, and let `η i` be elements of a
commutative group `M` which respect every relation among the `u i` modulo `n`-th powers of `G`.
Then the `η i` are the values of a homomorphism on the group generated by the `u i`, trivial on
the `n`-th powers of `G`. -/
theorem exists_monoidHom_subgroupOf_range_powMonoidHom_apply_mk_eq {M ι : Type*} [CommGroup M]
    [Fintype ι] {n : ℕ} (u : ι → G) (η : ι → M)
    (hη : ∀ (e : ι → ℤ) (y : G), y ^ n = ∏ i, u i ^ e i → ∏ i, η i ^ e i = 1) :
    ∃ χ : Subgroup.closure (Set.range u) ⧸ (powMonoidHom n : G →* G).range.subgroupOf
        (Subgroup.closure (Set.range u)) →* M,
      ∀ i, χ (QuotientGroup.mk ⟨u i, Subgroup.subset_closure (Set.mem_range_self i)⟩) = η i := by
  classical
  set Δ : Subgroup G := Subgroup.closure (Set.range u)
  have hu (i : ι) : u i ∈ Δ := Subgroup.subset_closure (Set.mem_range_self i)
  -- The monomials in the `u i` and in the `η i`, as homomorphisms on the exponent vectors.
  have hcu (i j : ι) : Commute (u i) (u j) := .all _ _
  have hcη (i j : ι) : Commute (η i) (η j) := .all _ _
  let g : (ι → Multiplicative ℤ) →* Δ := (TauCeti.zpowersPiHom u hcu).codRestrict Δ fun v ↦
    (TauCeti.range_zpowersPiHom u hcu).le ⟨v, rfl⟩
  let f : (ι → Multiplicative ℤ) →* M := TauCeti.zpowersPiHom η hcη
  have hg_apply (v : ι → Multiplicative ℤ) : (g v : G) = ∏ i, u i ^ (v i).toAdd :=
    TauCeti.zpowersPiHom_apply_eq_prod u hcu v
  have hg : Function.Surjective g := fun x ↦ by
    obtain ⟨v, hv⟩ := (TauCeti.range_zpowersPiHom u hcu).ge x.property
    exact ⟨v, Subtype.ext hv⟩
  set N := (powMonoidHom n : G →* G).range.subgroupOf Δ
  have hker : ((QuotientGroup.mk' N).comp g).ker ≤ f.ker := fun v hv ↦ by
    obtain ⟨y, hy⟩ := Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hv)
    rw [MonoidHom.mem_ker, TauCeti.zpowersPiHom_apply_eq_prod η hcη]
    exact hη _ y (hy.trans (hg_apply v))
  refine ⟨((QuotientGroup.mk' N).comp g).liftOfSurjective
    ((QuotientGroup.mk'_surjective N).comp hg) ⟨f, hker⟩, fun i ↦ ?_⟩
  have hgi : g (Pi.mulSingle i (.ofAdd 1)) = ⟨u i, hu i⟩ :=
    Subtype.ext (TauCeti.zpowersPiHom_mulSingle u hcu i)
  have hfi : f (Pi.mulSingle i (.ofAdd 1)) = η i := TauCeti.zpowersPiHom_mulSingle η hcη i
  rw [← hgi, ← hfi]
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

end QuotientGroup

end
