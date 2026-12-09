/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.JordanHolder
public import TauCeti.GroupTheory.Commutator.Basic
public import TauCeti.GroupTheory.NormalSubgroup.Lattice

/-!
# Chief series of a group with operators

Let a monoid `Γ` act on a group `G` by endomorphisms (`MulDistribMulAction Γ G`). The normal
subgroups of `G` that are stable under `Γ` form a complete sublattice
`TauCeti.stableNormalSubgroups Γ G` of `Subgroup G`, with underlying type
`TauCeti.StableNormalSubgroup Γ G`. Like the lattice of all normal subgroups, it satisfies
Dedekind's modular law, so Mathlib's Jordan–Hölder theory of `CompositionSeries` applies to it.

A **`Γ`-chief series** is a composition series in this lattice: a chain of `Γ`-stable normal
subgroups in which each term is covered by the next among the `Γ`-stable normal subgroups. For
`M ≤ N` stable, `Γ` acts on the factor `N ⧸ M`, and the **Jordan–Hölder theorem** for `Γ`-chief
series says that two `Γ`-chief series with the same ends have the same factors up to
`Γ`-equivariant isomorphism and reordering. When `Γ` acts trivially, the `Γ`-stable normal
subgroups are all the normal subgroups, and this is the Jordan–Hölder theorem for the chief series
of `TauCeti.ChiefSeries`. For nilpotent groups, in particular finite `p`-groups, `Γ`-chief series
are the maximal central `Γ`-series, see `TauCeti.GroupTheory.Nilpotent.StableChiefSeries`; for
`p`-groups their factors are moreover elementary abelian, see
`TauCeti.GroupTheory.PGroup.StableChiefSeries`.

## Main definitions

* `TauCeti.StableNormalSubgroup Γ G`: the complete modular lattice of `Γ`-stable normal subgroups.
* `TauCeti.StableNormalSubgroup.Factor M N`: the factor `N ⧸ M`, with its induced `Γ`-action.
* `TauCeti.StableNormalSubgroup.torsionBy x y hc n`: when `y ⧸ x` is central, the elements of `y`
  whose `n`-th power lies in `x`, as a `Γ`-stable normal subgroup.
* `TauCeti.StableNormalSubgroup.FactorIso p q`: the factors of the pairs `p` and `q` are
  isomorphic as groups with `Γ`-action.
* `TauCeti.StableChiefSeries Γ G`: `Γ`-chief series of `G`.
* `TauCeti.StableNormalSubgroup.mapEquiv`, `TauCeti.StableChiefSeries.map`: transport along a
  `Γ`-equivariant group isomorphism.

## Main results

* `TauCeti.StableNormalSubgroup.commutator_top_mem_stableNormalSubgroups`: `⁅N, ⊤⁆` is again a
  `Γ`-stable normal subgroup.
* `TauCeti.exists_stableChiefSeries`: a group with both chain conditions on `Γ`-stable normal
  subgroups, for instance a finite group, has a `Γ`-chief series from `⊥` to `⊤`.
* `TauCeti.StableNormalSubgroup.factorIso_sup_left`: the second isomorphism theorem
  `(x ⊔ y) ⧸ x ≅ y ⧸ (x ⊓ y)`, `Γ`-equivariantly.
* `TauCeti.StableChiefSeries.exists_equiv_factorIso`: **Jordan–Hölder for `Γ`-chief series**.
* `TauCeti.StableChiefSeries.factorIso_map`: a `Γ`-equivariant isomorphism transports a `Γ`-chief
  series together with its factors.

## References

* N. Bourbaki, *Algebra I*, Chapter I, §4.7 (Jordan–Hölder theorem for groups with operators).
-/

public section

open Subgroup

namespace TauCeti

variable (Γ G : Type*) [Monoid Γ] [Group G] [MulDistribMulAction Γ G]

/-- The normal subgroups of `G` that are stable under the action of `Γ`, as a complete sublattice
of `Subgroup G`: arbitrary joins and meets of such subgroups are again such subgroups. -/
def stableNormalSubgroups : CompleteSublattice (Subgroup G) :=
  CompleteSublattice.mk' {N | N.Normal ∧ ∀ γ : Γ, ∀ x ∈ N, γ • x ∈ N}
    (fun s hs ↦ ⟨sSup_normal s fun N hN ↦ (hs hN).1, fun γ x hx ↦
      (sSup_le (a := (sSup s).comap (MulDistribMulAction.toMonoidHom G γ))
        fun N hN y hy ↦ le_sSup hN ((hs hN).2 γ y hy)) hx⟩)
    fun s hs ↦ ⟨by rw [sInf_eq_iInf']; exact normal_iInf_normal fun N : s ↦ (hs N.property).1,
      fun γ x hx ↦ mem_sInf.mpr fun N hN ↦ (hs hN).2 γ x (mem_sInf.mp hx N hN)⟩

variable {Γ G} in
@[simp]
theorem mem_stableNormalSubgroups {N : Subgroup G} :
    N ∈ stableNormalSubgroups Γ G ↔ N.Normal ∧ ∀ γ : Γ, ∀ x ∈ N, γ • x ∈ N :=
  Iff.rfl

/-- The complete lattice of `Γ`-stable normal subgroups of `G`, ordered by inclusion. -/
abbrev StableNormalSubgroup : Type _ :=
  stableNormalSubgroups Γ G

namespace StableNormalSubgroup

variable {Γ G}

/-- The underlying subgroup of a `Γ`-stable normal subgroup is normal. -/
instance (N : StableNormalSubgroup Γ G) : (N : Subgroup G).Normal :=
  N.property.1

/-- A `Γ`-stable normal subgroup is closed under the action of `Γ`. -/
theorem smul_mem (N : StableNormalSubgroup Γ G) (γ : Γ) {x : G} (hx : x ∈ (N : Subgroup G)) :
    γ • x ∈ (N : Subgroup G) :=
  N.property.2 γ x hx

@[simp, norm_cast]
theorem coe_sup (M N : StableNormalSubgroup Γ G) :
    ((M ⊔ N : StableNormalSubgroup Γ G) : Subgroup G) = (M : Subgroup G) ⊔ N :=
  rfl

@[simp, norm_cast]
theorem coe_inf (M N : StableNormalSubgroup Γ G) :
    ((M ⊓ N : StableNormalSubgroup Γ G) : Subgroup G) = (M : Subgroup G) ⊓ N :=
  rfl

/-- **Dedekind's modular law** for `Γ`-stable normal subgroups. -/
instance instIsModularLattice : IsModularLattice (StableNormalSubgroup Γ G) where
  sup_inf_le_assoc_of_le {_} B {_} h :=
    Subtype.coe_le_coe.mp (sup_inf_assoc_of_le_of_normal (B : Subgroup G) h).le

/-- The commutator subgroup `⁅N, ⊤⁆` of a `Γ`-stable normal subgroup `N` is `Γ`-stable. -/
theorem commutator_top_mem_stableNormalSubgroups (N : StableNormalSubgroup Γ G) :
    ⁅(N : Subgroup G), ⊤⁆ ∈ stableNormalSubgroups Γ G := by
  refine mem_stableNormalSubgroups.mpr ⟨inferInstance, fun γ ↦ ?_⟩
  have : ⁅(N : Subgroup G), ⊤⁆ ≤ (⁅(N : Subgroup G), ⊤⁆ : Subgroup G).comap
      (MulDistribMulAction.toMonoidHom G γ) := commutator_le.mpr fun a ha g _ ↦ by
    rw [mem_comap, map_commutatorElement]
    exact commutator_mem_commutator (N.smul_mem γ ha) (mem_top _)
  exact fun a ha ↦ this ha

/-- The elements of `y` whose `n`-th power lies in `x`, for `Γ`-stable normal subgroups `x` and `y`
with `⁅y, ⊤⁆ ≤ x`, that is, with `y ⧸ x` central in `G ⧸ x`. Centrality makes this the preimage
in `y` of the `n`-torsion of the abelian group `y ⧸ x`, so it is a `Γ`-stable normal subgroup. -/
def torsionBy (x y : StableNormalSubgroup Γ G) (hc : ⁅(y : Subgroup G), ⊤⁆ ≤ (x : Subgroup G))
    (n : ℕ) : StableNormalSubgroup Γ G :=
  ⟨{ carrier := {b | b ∈ (y : Subgroup G) ∧ b ^ n ∈ (x : Subgroup G)}
     mul_mem' := fun {b c} hb hc' ↦ ⟨mul_mem hb.1 hc'.1, by
       have hbc : Commute (b : G ⧸ (x : Subgroup G)) c :=
         QuotientGroup.commute_mk_iff.mpr (hc (commutator_mem_commutator hb.1 (mem_top c)))
       have hbn : (b : G ⧸ (x : Subgroup G)) ^ n = 1 := by
         rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hb.2
       have hcn : (c : G ⧸ (x : Subgroup G)) ^ n = 1 := by
         rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hc'.2
       rw [← QuotientGroup.eq_one_iff]
       simp [hbc.mul_pow, hbn, hcn]⟩
     one_mem' := ⟨one_mem _, by simp⟩
     inv_mem' := fun {b} hb ↦ ⟨inv_mem hb.1, by simpa [inv_pow] using inv_mem hb.2⟩ },
    ⟨fun b hb g ↦ ⟨(inferInstance : (y : Subgroup G).Normal).conj_mem b hb.1 g, by
      simpa [conj_pow] using (inferInstance : (x : Subgroup G).Normal).conj_mem _ hb.2 g⟩⟩,
    fun γ b hb ↦ ⟨y.smul_mem γ hb.1, by simpa [smul_pow'] using x.smul_mem γ hb.2⟩⟩

@[simp]
theorem mem_torsionBy {x y : StableNormalSubgroup Γ G}
    {hc : ⁅(y : Subgroup G), ⊤⁆ ≤ (x : Subgroup G)} {n : ℕ} {b : G} :
    b ∈ (x.torsionBy y hc n : Subgroup G) ↔ b ∈ (y : Subgroup G) ∧ b ^ n ∈ (x : Subgroup G) :=
  Iff.rfl

/-- `Γ` acts on each `Γ`-stable normal subgroup by restriction. -/
instance (N : StableNormalSubgroup Γ G) : MulDistribMulAction Γ (N : Subgroup G) where
  smul γ x := ⟨γ • (x : G), N.smul_mem γ x.property⟩
  one_smul x := Subtype.ext (one_smul Γ (x : G))
  mul_smul γ δ x := Subtype.ext (mul_smul γ δ (x : G))
  smul_mul γ x y := Subtype.ext (smul_mul' γ (x : G) y)
  smul_one γ := Subtype.ext (smul_one γ)

@[simp, norm_cast]
theorem coe_smul (N : StableNormalSubgroup Γ G) (γ : Γ) (x : (N : Subgroup G)) :
    ((γ • x : (N : Subgroup G)) : G) = γ • (x : G) :=
  rfl

/-- The **factor** `N ⧸ M` of two `Γ`-stable normal subgroups, that is, `N ⧸ M.subgroupOf N`.
When `M ≤ N` this is the quotient of `N` by `M`. -/
abbrev Factor (M N : StableNormalSubgroup Γ G) : Type _ :=
  (N : Subgroup G) ⧸ (M : Subgroup G).subgroupOf N

/-- `Γ` acts on the factor `N ⧸ M` through its action on `N`. -/
instance (M N : StableNormalSubgroup Γ G) : MulDistribMulAction Γ (M.Factor N) where
  smul γ := QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom (N : Subgroup G) γ)
    fun _ hx ↦ M.smul_mem γ hx
  one_smul q := QuotientGroup.induction_on q fun x ↦ congrArg QuotientGroup.mk (one_smul Γ x)
  mul_smul γ δ q :=
    QuotientGroup.induction_on q fun x ↦ congrArg QuotientGroup.mk (mul_smul γ δ x)
  smul_mul _ := map_mul _
  smul_one _ := map_one _

@[simp]
theorem smul_mk {M N : StableNormalSubgroup Γ G} (γ : Γ) (x : (N : Subgroup G)) :
    γ • (x : M.Factor N) = ((γ • x : (N : Subgroup G)) : M.Factor N) :=
  rfl

/-- The factor `N ⧸ M` is nontrivial when `M < N`. -/
theorem nontrivial_factor_of_lt {M N : StableNormalSubgroup Γ G} (h : M < N) :
    Nontrivial (M.Factor N) := by
  obtain ⟨x, hxN, hxM⟩ := exists_mem_notMem_of_lt (Subtype.coe_lt_coe.mpr h)
  refine ⟨(⟨x, hxN⟩ : (N : Subgroup G)), 1, fun hx ↦ hxM ?_⟩
  rwa [QuotientGroup.eq_one_iff, mem_subgroupOf] at hx

section FactorIso

variable {G' G'' : Type*} [Group G'] [MulDistribMulAction Γ G'] [Group G'']
  [MulDistribMulAction Γ G'']

/-- The factor `p.2 ⧸ p.1` of a pair of `Γ`-stable normal subgroups of `G` and the factor
`q.2 ⧸ q.1` of a pair of `Γ`-stable normal subgroups of `G'` are isomorphic as groups with
`Γ`-action: some group isomorphism between them commutes with the action of `Γ`. -/
def FactorIso (p : StableNormalSubgroup Γ G × StableNormalSubgroup Γ G)
    (q : StableNormalSubgroup Γ G' × StableNormalSubgroup Γ G') : Prop :=
  ∃ e : p.1.Factor p.2 ≃* q.1.Factor q.2, ∀ (γ : Γ) (a : p.1.Factor p.2), e (γ • a) = γ • e a

theorem FactorIso.refl (p : StableNormalSubgroup Γ G × StableNormalSubgroup Γ G) :
    FactorIso p p :=
  ⟨MulEquiv.refl _, fun _ _ ↦ rfl⟩

theorem FactorIso.symm {p : StableNormalSubgroup Γ G × StableNormalSubgroup Γ G}
    {q : StableNormalSubgroup Γ G' × StableNormalSubgroup Γ G'} (h : FactorIso p q) :
    FactorIso q p := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun γ a ↦ e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])⟩

theorem FactorIso.trans {p : StableNormalSubgroup Γ G × StableNormalSubgroup Γ G}
    {q : StableNormalSubgroup Γ G' × StableNormalSubgroup Γ G'}
    {r : StableNormalSubgroup Γ G'' × StableNormalSubgroup Γ G''} (hpq : FactorIso p q)
    (hqr : FactorIso q r) : FactorIso p r := by
  obtain ⟨e, he⟩ := hpq
  obtain ⟨f, hf⟩ := hqr
  exact ⟨e.trans f, fun γ a ↦ by rw [MulEquiv.trans_apply, he, hf, MulEquiv.trans_apply]⟩

end FactorIso

/-- The **second isomorphism theorem** for `Γ`-stable normal subgroups: the factors `(x ⊔ y) ⧸ x`
and `y ⧸ (x ⊓ y)` are isomorphic as groups with `Γ`-action. -/
theorem factorIso_sup_left (x y : StableNormalSubgroup Γ G) : FactorIso (x, x ⊔ y) (x ⊓ y, y) := by
  rw [sup_comm]
  let e : (x ⊓ y).Factor y ≃* x.Factor (y ⊔ x) :=
    (QuotientGroup.quotientMulEquivOfEq (by rw [coe_inf, inf_subgroupOf_right])).trans
      (QuotientGroup.quotientInfEquivProdNormalQuotient (y : Subgroup G) x)
  -- Mathlib's second isomorphism theorem is built from `QuotientGroup.kerLift` of the natural map
  -- `y → (y ⊔ x) ⧸ x`, so it sends the class of `b ∈ y` to the class of `b`; Mathlib states no
  -- lemma for this, so it is recorded here by unfolding.
  have he (b : (y : Subgroup G)) :
      e b = (inclusion (le_sup_left : (y : Subgroup G) ≤ y ⊔ x) b : x.Factor (y ⊔ x)) :=
    rfl
  refine FactorIso.symm ⟨e, fun γ a ↦ QuotientGroup.induction_on a fun b ↦ ?_⟩
  rw [smul_mk, he, he, smul_mk]
  exact congrArg QuotientGroup.mk (Subtype.ext rfl)

/-- Intervals that are isomorphic in the sense of the Jordan–Hölder lattice of `Γ`-stable normal
subgroups have factors that are isomorphic as groups with `Γ`-action. -/
theorem factorIso_of_iso {p q : StableNormalSubgroup Γ G × StableNormalSubgroup Γ G}
    (h : JordanHolderLattice.Iso p q) : FactorIso p q :=
  JordanHolderLattice.Iso.rel FactorIso (FactorIso.refl _) FactorIso.symm FactorIso.trans
    (fun _ ↦ factorIso_sup_left _ _) h

section Map

variable {G' : Type*} [Group G'] [MulDistribMulAction Γ G']

/-- A `Γ`-equivariant group isomorphism `G ≃* G'` maps the `Γ`-stable normal subgroups of `G`
order-isomorphically onto those of `G'`, by taking images. -/
def mapEquiv (e : G ≃* G') (he : ∀ (γ : Γ) (x : G), e (γ • x) = γ • e x) :
    StableNormalSubgroup Γ G ≃o StableNormalSubgroup Γ G' where
  toFun N := ⟨(N : Subgroup G).map (e : G →* G'),
    (inferInstance : (N : Subgroup G).Normal).map _ e.surjective,
    fun γ _ ⟨x, hx, hxe⟩ ↦ ⟨γ • x, N.smul_mem γ hx, (he γ x).trans (congrArg (γ • ·) hxe)⟩⟩
  invFun N := ⟨(N : Subgroup G').comap (e : G →* G'),
    (inferInstance : (N : Subgroup G').Normal).comap _,
    fun γ x hx ↦ by simpa [he] using N.smul_mem γ (mem_comap.mp hx)⟩
  left_inv N := Subtype.ext (comap_map_eq_self_of_injective e.injective _)
  right_inv N := Subtype.ext (map_comap_eq_self_of_surjective e.surjective _)
  map_rel_iff' := Subtype.coe_le_coe.symm.trans (map_le_map_iff_of_injective e.injective)

@[simp]
theorem coe_mapEquiv (e : G ≃* G') (he : ∀ (γ : Γ) (x : G), e (γ • x) = γ • e x)
    (N : StableNormalSubgroup Γ G) :
    (mapEquiv e he N : Subgroup G') = (N : Subgroup G).map (e : G →* G') :=
  (rfl)

@[simp]
theorem coe_mapEquiv_symm (e : G ≃* G') (he : ∀ (γ : Γ) (x : G), e (γ • x) = γ • e x)
    (N : StableNormalSubgroup Γ G') :
    ((mapEquiv e he).symm N : Subgroup G) = (N : Subgroup G').comap (e : G →* G') :=
  (rfl)

/-- A `Γ`-equivariant group isomorphism `e : G ≃* G'` induces a `Γ`-equivariant isomorphism from
the factor `N ⧸ M` onto the factor `e(N) ⧸ e(M)`. -/
theorem factorIso_mapEquiv (e : G ≃* G') (he : ∀ (γ : Γ) (x : G), e (γ • x) = γ • e x)
    (p : StableNormalSubgroup Γ G × StableNormalSubgroup Γ G) :
    FactorIso p (mapEquiv e he p.1, mapEquiv e he p.2) := by
  have hmap : ((p.1 : Subgroup G).subgroupOf p.2).map (e.subgroupMap (p.2 : Subgroup G)) =
      ((p.1 : Subgroup G).map (e : G →* G')).subgroupOf ((p.2 : Subgroup G).map (e : G →* G')) := by
    ext ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := hz
    simpa [mem_subgroupOf, Subtype.ext_iff] using fun _ ↦ hx
  let f : p.1.Factor p.2 ≃* (mapEquiv e he p.1).Factor (mapEquiv e he p.2) :=
    QuotientGroup.congr _ _ (e.subgroupMap _) hmap
  have hf (x : (p.2 : Subgroup G)) : f x =
      ((⟨e x, x, x.property, rfl⟩ : (mapEquiv e he p.2 : Subgroup G')) :
        (mapEquiv e he p.1).Factor (mapEquiv e he p.2)) :=
    QuotientGroup.congr_mk _ _ _ _ _
  refine ⟨f, fun γ a ↦ QuotientGroup.induction_on a fun x ↦ ?_⟩
  rw [smul_mk, hf, hf, smul_mk]
  exact congrArg QuotientGroup.mk (Subtype.ext ((congrArg e (coe_smul p.2 γ x)).trans (he γ x)))

end Map

end StableNormalSubgroup

/-- A **`Γ`-chief series** of `G`: a composition series in the modular lattice of `Γ`-stable
normal subgroups of `G`, each term covered by the next among the `Γ`-stable normal subgroups. -/
abbrev StableChiefSeries : Type _ :=
  CompositionSeries (StableNormalSubgroup Γ G)

variable {Γ G} in
/-- A group satisfying both chain conditions on `Γ`-stable normal subgroups, for instance a finite
group, has a `Γ`-chief series from `⊥` to `⊤`. -/
theorem exists_stableChiefSeries [WellFoundedLT (StableNormalSubgroup Γ G)]
    [WellFoundedGT (StableNormalSubgroup Γ G)] :
    ∃ s : StableChiefSeries Γ G, s.head = ⊥ ∧ s.last = ⊤ := by
  obtain ⟨f, f0, n, hn⟩ :=
    exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (StableNormalSubgroup Γ G)
  exact ⟨⟨n, fun i ↦ f i, fun i ↦ hn.2 i i.isLt⟩, f0.eq_bot, hn.1.eq_top⟩

namespace StableChiefSeries

open StableNormalSubgroup

variable {Γ G}

/-- **Jordan–Hölder for `Γ`-chief series.** Two `Γ`-chief series with the same first and last
terms, for instance two `Γ`-chief series from `⊥` to `⊤`, have the same length, and their factors
correspond under a bijection of the indices by `Γ`-equivariant isomorphisms. -/
theorem exists_equiv_factorIso (s t : StableChiefSeries Γ G) (h₁ : s.head = t.head)
    (h₂ : s.last = t.last) :
    ∃ e : Fin s.length ≃ Fin t.length, ∀ i : Fin s.length,
      FactorIso (s i.castSucc, s i.succ) (t (e i).castSucc, t (e i).succ) := by
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s t h₁ h₂
  exact ⟨e, fun i ↦ factorIso_of_iso (he i)⟩

variable {G' : Type*} [Group G'] [MulDistribMulAction Γ G']

/-- The image of a `Γ`-chief series of `G` under a `Γ`-equivariant group isomorphism `G ≃* G'`.
Its body is exposed because the index type of the image depends on its length. -/
@[expose] def map (s : StableChiefSeries Γ G) (e : G ≃* G')
    (he : ∀ (γ : Γ) (x : G), e (γ • x) = γ • e x) :
    StableChiefSeries Γ G' :=
  RelSeries.map s ⟨mapEquiv e he, fun h ↦ (apply_covBy_apply_iff (mapEquiv e he)).mpr h⟩

@[simp]
theorem map_apply (s : StableChiefSeries Γ G) (e : G ≃* G')
    (he : ∀ (γ : Γ) (x : G), e (γ • x) = γ • e x) (i : Fin (s.length + 1)) :
    s.map e he i = mapEquiv e he (s i) :=
  rfl

@[simp]
theorem length_map (s : StableChiefSeries Γ G) (e : G ≃* G')
    (he : ∀ (γ : Γ) (x : G), e (γ • x) = γ • e x) :
    (s.map e he).length = s.length :=
  rfl

/-- The factors of the image of a `Γ`-chief series under a `Γ`-equivariant isomorphism are
`Γ`-equivariantly isomorphic to the corresponding factors of the original series. -/
theorem factorIso_map (s : StableChiefSeries Γ G) (e : G ≃* G')
    (he : ∀ (γ : Γ) (x : G), e (γ • x) = γ • e x) (i : Fin s.length) :
    FactorIso (s i.castSucc, s i.succ) (s.map e he i.castSucc, s.map e he i.succ) :=
  factorIso_mapEquiv e he _

end StableChiefSeries

end TauCeti
