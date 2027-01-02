/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Transfer
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.GroupTheory.GroupExtension.Restriction
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Transfer.Basic

/-!
# The transfer of a group extension with abelian kernel

Let `1 → M → E → G → 1` be a group extension of a finite group `G` by an abelian group `M`. The
image of `M` has finite index in `E`, so the transfer is a homomorphism `E → M`. This file computes
it. On `M` it is the norm `m ↦ ∏ g, g • m`. On the value at `g` of a section with factor set `α` it
is the product `∏ h, α (h, g)`, which is the formula of Nakayama for the reciprocity map. The values
are fixed by `G`, so the transfer gives a homomorphism from the abelianization of `E` to `Mᴳ`.

For the relative Weil group of a Galois extension `L/K` of number fields, `M` is the idele class
group of `L`, and this homomorphism compares the abelianization with the idele class group of `K`.

## Main definitions

* `GroupExtension.transfer`: the transfer `E →* M`.
* `GroupExtension.InducesAction.abelianizationTransfer`: the induced map from the
  abelianization of `E` to the fixed points of `G` in `M`.

## Main results

* `GroupExtension.transfer_eq_prod_of_bijective`, `GroupExtension.Section.transfer_eq_prod`: the
  transfer computed with representatives of the elements of `G`, and with a section.
* `GroupExtension.InducesAction.transfer_inl`: on the kernel the transfer is the norm.
* `GroupExtension.Section.transfer_section`: on a section the transfer is a product of values of
  the factor set.
* `GroupExtension.InducesAction.transfer_apply_eq_prod_smul`: the transfer after a morphism of
  extensions, and `GroupExtension.transfer_apply_of_bijective`: its invariance under a morphism that
  is the identity on the kernel and bijective on the quotients.
* `GroupExtension.InducesAction.transfer_eq_prod_smul_of_pow_eq`: the transfer of an element whose
  power by the order of its image in `G` is known.
* `GroupExtension.InducesAction.smul_transfer`: the values of the transfer are fixed by `G`.
* `GroupExtension.transfer_restrict_ker_comp`: transitivity of the transfer.
* `GroupExtension.transfer_transfer_comp_symm`: transitivity of the transfer for an extension whose
  middle group is a subgroup of finite index.
* `GroupExtension.InducesAction.transfer_restrict_conjNormal`: over a normal subgroup `H` of `G`,
  the transfer is equivariant for conjugation by `E`.
* `GroupExtension.map_inl_transfer`: a homomorphism from `E` to a commutative group takes on the
  transfer of `e` the `|G|`-th power of its value at `e`.
* `GroupExtension.InducesAction.existsUnique_comp_inl_eq`: a `G`-invariant homomorphism from `M` to
  a commutative group in which `|G|`-th roots exist and are unique extends uniquely to `E`.
* `GroupExtension.InducesAction.ker_transfer_eq_commutator`,
  `GroupExtension.InducesAction.range_transfer_eq_fixedPoints`: if the induced map is injective, the
  kernel of the transfer is the commutator subgroup; if it is surjective, the values of the transfer
  are the fixed points of `G`.
* `GroupExtension.InducesAction.exists_transfer_eq_prod_smul_iff`: if the induced map is injective,
  the transfer of `e` is a norm from `M` exactly when the image of `e` in `G` is a product of
  commutators.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XIII, Section 2.
* J.-P. Serre, *Local Fields*, Chapter VII, Section 8, and Chapter XI, Section 3.
-/

public section

open TauCeti.GroupExtension

namespace GroupExtension

variable {M E G : Type*} [CommGroup M] [Group E] [Group G] (S : GroupExtension M E G)

/-- The **transfer** `E →* M` of an extension of a finite group `G` by an abelian group `M`. -/
noncomputable def transfer [Finite G] : E →* M :=
  haveI := S.finiteIndex_range_inl
  MonoidHom.transfer (MonoidHom.ofInjective S.inl_injective).symm.toMonoidHom

/-- The transfer of an extension is `MonoidHom.transfer` for the image of the kernel. -/
theorem transfer_def [Finite G] :
    haveI := S.finiteIndex_range_inl
    S.transfer = MonoidHom.transfer (MonoidHom.ofInjective S.inl_injective).symm.toMonoidHom :=
  (rfl)

variable {S}

/-- **The transfer computed with representatives** `f i ∈ E` of the elements of `G`, indexed by a
finite type `ι`. If `f i * e = m i * f (π i)` with `m i ∈ M` for all `i`, then the transfer of `e`
is the product of the elements `m i`. -/
theorem transfer_eq_prod_of_bijective [Finite G] {ι : Type*} [Fintype ι] (f : ι → E)
    (hf : Function.Bijective fun i ↦ S.rightHom (f i)) {e : E} (π : ι → ι) {m : ι → M}
    (hm : ∀ i, f i * e = S.inl (m i) * f (π i)) : S.transfer e = ∏ i, m i := by
  have hcoe (x y : E) : (x : E ⧸ S.inl.range) = y ↔ S.rightHom x = S.rightHom y := by
    rw [QuotientGroup.eq_iff_div_mem, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div,
      div_eq_one]
  rw [S.transfer_def, MonoidHom.transfer_eq_prod_mul_of_bijective _ f
    ⟨fun i j h ↦ hf.1 ((hcoe _ _).1 h), fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H x => exact (hf.2 (S.rightHom x)).imp fun _ h ↦ (hcoe _ _).2 h⟩ e π fun i ↦ by
      rw [hm, hcoe, map_mul, S.rightHom_inl, one_mul]]
  refine Fintype.prod_congr _ _ fun i ↦ (MulEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
  simp [MonoidHom.ofInjective_apply, hm i]

/-- **The transfer computed with a section** `σ`. If `σ g * e = m g * σ (g * ē)` for all `g`, where
`ē` is the image of `e` in `G`, then the transfer of `e` is the product of the elements `m g`. -/
theorem Section.transfer_eq_prod [Fintype G] (σ : S.Section) {e : E} {m : G → M}
    (hm : ∀ g, σ g * e = S.inl (m g) * σ (g * S.rightHom e)) : S.transfer e = ∏ g, m g :=
  transfer_eq_prod_of_bijective σ (by simp only [σ.rightHom_section]; exact Function.bijective_id)
    _ hm

/-- **On a section the transfer is the product of Nakayama** of the factor set `α`: the transfer of
`σ g` is the product of the values `α (h, g)`. -/
theorem Section.transfer_section [Fintype G] (σ : S.Section) (g : G) :
    S.transfer (σ g) = ∏ h, factorSetFun σ (h, g) :=
  σ.transfer_eq_prod fun h ↦ by rw [section_mul, σ.rightHom_section]

variable (S) in
/-- A homomorphism from `E` to a commutative group takes on the transfer of `e` the `|G|`-th power
of its value at `e`. -/
theorem map_inl_transfer [Finite G] {A : Type*} [CommGroup A] (ψ : E →* A) (e : E) :
    ψ (S.inl (S.transfer e)) = ψ e ^ Nat.card G := by
  have := S.finiteIndex_range_inl
  rw [← S.index_range_inl, ← MonoidHom.transfer_comp_subtype ψ e, S.transfer_def,
    ← MonoidHom.comp_apply ψ, ← MonoidHom.comp_apply (ψ.comp S.inl), ← MonoidHom.transfer_comp]
  congr 2
  ext x
  simp [MonoidHom.apply_ofInjective_symm]

/-- Restricting an extension to the whole quotient does not change the transfer. -/
theorem transfer_restrict_of_eq_top [Finite G] {H : Subgroup G} (hH : H = ⊤)
    (x : H.comap S.rightHom) : (S.restrict H).transfer x = S.transfer x := by
  have := Fintype.ofFinite G
  let σ := S.surjInvRightHom
  choose m hm using fun g : G ↦ S.exists_eq_inl_mul_of_rightHom_eq
    (e := σ g * x) (e' := σ (g * S.rightHom x)) (by simp [σ])
  rw [σ.transfer_eq_prod hm]
  refine transfer_eq_prod_of_bijective (S := S.restrict H) (fun g : G ↦ ⟨σ g, by simp [hH]⟩)
    ⟨fun g h hgh ↦ ?_, fun h ↦ ⟨h, Subtype.ext ?_⟩⟩ (· * S.rightHom x) fun g ↦ Subtype.ext ?_
  · simpa [σ] using congrArg Subtype.val hgh
  · simp [σ]
  · simpa using hm g

/-- **Transitivity of the transfer for a subextension.** Let `T` be an extension of a finite group
by `M` whose middle group is identified by `e` with a subgroup `H` of finite index in `E`,
compatibly with the inclusions of `M`. The transfer from `E` to `H` of the transfer of `T` is the
transfer of `S`. -/
theorem transfer_transfer_comp_symm {E' G' : Type*} [Group E'] [Group G'] [Finite G] [Finite G']
    {T : GroupExtension M E' G'} {H : Subgroup E} [H.FiniteIndex] (e : E' ≃* H)
    (he : ∀ m, (e (T.inl m) : E) = S.inl m) :
    MonoidHom.transfer (T.transfer.comp e.symm.toMonoidHom) = S.transfer := by
  have := S.finiteIndex_range_inl
  have := T.finiteIndex_range_inl
  have hle : S.inl.range ≤ H := by
    rintro _ ⟨m, rfl⟩
    exact he m ▸ (e (T.inl m)).property
  rw [S.transfer_def, ← MonoidHom.transfer_transfer hle]
  congr 1
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, T.transfer_def]
  -- `e` carries the image of `M` in the middle group of `T` to its image in `H`.
  refine (MonoidHom.transfer_apply_of_mulEquiv
    (MonoidHom.ofInjective T.inl_injective).symm.toMonoidHom e
    (H' := S.inl.range.subgroupOf H) ?_ _ (fun z ↦ S.inl_injective ?_) y).symm
  · ext x
    obtain ⟨z, rfl⟩ := e.surjective x
    simp [Subgroup.mem_subgroupOf, ← he]
  · obtain ⟨m, rfl⟩ := (MonoidHom.ofInjective T.inl_injective).surjective z
    simp [MonoidHom.apply_ofInjective_symm, MonoidHom.ofInjective_apply, he]

/-- **Transitivity of the transfer.** For `q : G →* Q` and `r : Q →* R`, let `σ k ∈ E` be
representatives of the elements `k` of `ker r`. If `x` lies over `ker (r ∘ q)` and
`σ k * x = z k * σ (k * y)`, where `z k` lies over `ker q`, then the transfer of `x` over
`ker (r ∘ q)` is the product of the transfers of the `z k` over `ker q`. -/
theorem transfer_restrict_ker_comp {Q R : Type*} [Group Q] [Group R] (q : G →* Q) (r : Q →* R)
    [Finite q.ker] [Fintype r.ker] [Finite (r.comp q).ker] (σ : r.ker → E)
    (hσ : ∀ k, q (S.rightHom (σ k)) = k) (x : (r.comp q).ker.comap S.rightHom) (y : r.ker)
    (z : r.ker → q.ker.comap S.rightHom) (hz : ∀ k, (z k : E) * σ (k * y) = σ k * x) :
    (S.restrict (r.comp q).ker).transfer x = ∏ k, (S.restrict q.ker).transfer (z k) := by
  let T := S.restrict (r.comp q).ker
  let H := (q.ker.comap S.rightHom).subgroupOf ((r.comp q).ker.comap S.rightHom)
  have hle : q.ker.comap S.rightHom ≤ (r.comp q).ker.comap S.rightHom :=
    Subgroup.comap_mono fun g hg ↦ by simp [MonoidHom.mem_ker.1 hg]
  have hKH : T.inl.range ≤ H := by
    rintro _ ⟨m, rfl⟩
    simp [T, H, Subgroup.mem_subgroupOf]
  have := T.finiteIndex_range_inl
  have := (S.restrict q.ker).finiteIndex_range_inl
  have := Subgroup.finiteIndex_of_le hKH
  -- The transfer from `H`, the inverse image of `ker q`, to `M` is that of `S.restrict q.ker`.
  have hinner := MonoidHom.transfer_apply_of_mulEquiv
    ((MonoidHom.ofInjective T.inl_injective).symm.toMonoidHom.comp
      (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle) (H' := (S.restrict q.ker).inl.range) (by
      ext a
      simp [T, H, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.ext_iff])
    (MonoidHom.ofInjective (S.restrict q.ker).inl_injective).symm.toMonoidHom fun h ↦
      S.inl_injective <| by
        rw [← S.restrict_inl q.ker, ← S.restrict_inl (r.comp q).ker]
        simp [T, MonoidHom.apply_ofInjective_symm, Subgroup.subgroupOfEquivOfLe_apply_coe hle h]
  -- The elements `σ k` represent the cosets of `H`.
  let f (k : r.ker) : (r.comp q).ker.comap S.rightHom := ⟨σ k, by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.comp_apply, hσ]
    exact k.property⟩
  have hcoe (a b : (r.comp q).ker.comap S.rightHom) :
      (a : _ ⧸ H) = b ↔ q (S.rightHom a) = q (S.rightHom b) := by
    rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_subgroupOf, Subgroup.mem_comap,
      MonoidHom.mem_ker, Subgroup.coe_div, map_div, map_div, div_eq_one]
  rw [T.transfer_def, ← MonoidHom.transfer_transfer hKH,
    MonoidHom.transfer_eq_prod_mul_of_bijective _ f ⟨fun k l h ↦ ?_, fun a ↦ ?_⟩ x (· * y)
      fun k ↦ (hcoe _ _).2 ?_]
  · refine Fintype.prod_congr _ _ fun k ↦ (hinner _).symm.trans ?_
    rw [← transfer_def]
    exact congrArg _ (Subtype.ext (mul_inv_eq_of_eq_mul (hz k).symm))
  · simpa [f, hσ] using (hcoe _ _).1 h
  · induction a using QuotientGroup.induction_on with | H a => ?_
    exact ⟨⟨q (S.rightHom a), a.property⟩, (hcoe _ _).2 (hσ _)⟩
  · rw [Subgroup.coe_mul, ← hz, map_mul, map_mul, MonoidHom.mem_ker.1 (z k).property, one_mul]

variable [MulDistribMulAction G M]

/-- **On the kernel the transfer is the norm.** -/
theorem InducesAction.transfer_inl [Fintype G] (hS : S.InducesAction) (m : M) :
    S.transfer (S.inl m) = ∏ g : G, g • m :=
  S.surjInvRightHom.transfer_eq_prod fun g ↦ by
    rw [S.surjInvRightHom.inl_smul hS, S.rightHom_inl, mul_one, inv_mul_cancel_right]

/-- **The transfer on a subgroup of the quotient.** Let `ρ` be a morphism of extensions that is
`l : M₁ →* M` on the kernels and lies over `p : G₁ →* G`. If `f i ∈ G` are representatives of the
cosets of the image of `p`, in the sense that `(i, g) ↦ f i * p g` is a bijection onto `G`, then the
transfer of `ρ e` is the product of the elements `f i • l (transfer e)`. -/
theorem InducesAction.transfer_apply_eq_prod_smul {M₁ E₁ G₁ : Type*} [CommGroup M₁] [Group E₁]
    [Group G₁] {S₁ : GroupExtension M₁ E₁ G₁} [Finite G] [Finite G₁] (hS : S.InducesAction)
    {p : G₁ →* G} {l : M₁ →* M} {ρ : E₁ →* E} (hinl : ρ.comp S₁.inl = S.inl.comp l)
    (hright : S.rightHom.comp ρ = p.comp S₁.rightHom) {ι : Type*} [Fintype ι] {f : ι → G}
    (hf : Function.Bijective fun x : ι × G₁ ↦ f x.1 * p x.2) (e : E₁) :
    S.transfer (ρ e) = ∏ i, f i • l (S₁.transfer e) := by
  have := Fintype.ofFinite G₁
  let σ := S₁.surjInvRightHom
  let τ := S.surjInvRightHom
  choose m hm using fun g ↦ S₁.exists_eq_inl_mul_of_rightHom_eq
    (e := σ g * e) (e' := σ (g * S₁.rightHom e)) (by simp)
  have hσ := σ.rightHom_map_section ρ p hright
  rw [σ.transfer_eq_prod hm]
  simp only [map_prod, Finset.smul_prod', ← Fintype.prod_prod_type']
  refine transfer_eq_prod_of_bijective (fun x : ι × G₁ ↦ τ (f x.1) * ρ (σ x.2))
    (by simpa only [map_mul, τ.rightHom_section, hσ] using hf)
    (fun x ↦ (x.1, x.2 * S₁.rightHom e)) fun x ↦ ?_
  rw [mul_assoc, ← map_mul, hm, map_mul, τ.inl_smul hS, ← MonoidHom.comp_apply ρ, hinl,
    MonoidHom.comp_apply]
  group

omit [MulDistribMulAction G M] in
/-- **The transfer is invariant under morphisms that are bijective on the quotients.** Let `ρ` be a
morphism of extensions that is the identity on the kernel `M` and lies over a bijection of the
quotients. Then the transfer of `ρ e` is the transfer of `e`. -/
theorem transfer_apply_of_bijective {E₁ G₁ : Type*} [Group E₁] [Group G₁]
    {S₁ : GroupExtension M E₁ G₁} [Finite G] [Finite G₁] {p : G₁ →* G}
    (hp : Function.Bijective p) {ρ : E₁ →* E} (hinl : ρ.comp S₁.inl = S.inl)
    (hright : S.rightHom.comp ρ = p.comp S₁.rightHom) (e : E₁) :
    S.transfer (ρ e) = S₁.transfer e := by
  let := S.conjugationAction
  have hf : Function.Bijective fun x : Unit × G₁ ↦ (1 : G) * p x.2 := by
    simp only [one_mul]
    exact hp.comp (Equiv.punitProd G₁).bijective
  rw [S.inducesAction_conjugationAction.transfer_apply_eq_prod_smul (l := .id M) hinl hright
    (f := fun _ ↦ 1) hf, Fintype.prod_unique, one_smul, MonoidHom.id_apply]

/-- **The transfer of an element computed over the cosets of its image.** Let `g` be the image of
`e` in `G` and let `e ^ orderOf g = a ∈ M`. If the `t i` represent the left cosets of the cyclic
group generated by `g`, then the transfer of `e` is the product of the conjugates `t i • a`. -/
theorem InducesAction.transfer_eq_prod_smul_of_pow_eq [Finite G] (hS : S.InducesAction) {e : E}
    {a : M} (ha : e ^ orderOf (S.rightHom e) = S.inl a) {ι : Type*} [Fintype ι] (t : ι → G)
    (ht : Function.Bijective fun i ↦ (t i : G ⧸ Subgroup.zpowers (S.rightHom e))) :
    S.transfer e = ∏ i, t i • a := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (orderOf_pos (S.rightHom e)).ne'
  rw [hn] at ha
  let s := S.surjInvRightHom
  -- The elements `s (t i) * e ^ k` with `k ≤ n` represent the elements of `G`. Multiplication by
  -- `e` permutes them, except that it takes `s (t i) * e ^ n` to `(t i • a) * s (t i)`.
  rw [transfer_eq_prod_of_bijective (fun p : ι × Fin (n + 1) ↦ s (t p.1) * e ^ (p.2 : ℕ)) ?_
    (fun p ↦ (p.1, p.2 + 1)) (m := fun p ↦ if p.2 = Fin.last n then t p.1 • a else 1) ?_]
  · simp [Fintype.prod_prod_type]
  · simp only [map_mul, map_pow, s, S.surjInvRightHom.rightHom_section]
    refine ⟨fun ⟨i, k⟩ ⟨j, l⟩ h ↦ ?_, fun x ↦ ?_⟩
    · have hij : i = j := ht.1 <| by
        simpa using congrArg (QuotientGroup.mk (s := Subgroup.zpowers (S.rightHom e))) h
      subst hij
      exact Prod.ext rfl (Fin.ext (pow_injOn_Iio_orderOf (by simp [hn, k.is_le])
        (by simp [hn, l.is_le]) (mul_left_cancel h)))
    · obtain ⟨i, hi⟩ := ht.2 x
      obtain ⟨k, hk, hx⟩ := Finset.mem_image.1
        (mem_zpowers_iff_mem_range_orderOf.1 (QuotientGroup.eq.1 hi))
      exact ⟨(i, ⟨k, by simpa [hn] using hk⟩), by simp [hx]⟩
  · rintro ⟨i, k⟩
    induction k using Fin.lastCases with
    | last => simp [mul_assoc, ← pow_succ, ha, s, S.surjInvRightHom.inl_smul hS]
    | cast k => simp [mul_assoc, ← pow_succ, (Fin.castSucc_lt_last k).ne]

/-- The values of the transfer are fixed by `G`. -/
theorem InducesAction.smul_transfer [Finite G] (hS : S.InducesAction) (g : G) (e : E) :
    g • S.transfer e = S.transfer e := by
  have := S.finiteIndex_range_inl
  refine MonoidHom.apply_transfer_eq_self_of_conj _ (S.surjInvRightHom g)
    (MulDistribMulAction.toMonoidHom M g) (fun x ↦ ?_) e
  obtain ⟨m, rfl⟩ := (MonoidHom.ofInjective S.inl_injective).surjective x
  refine Eq.symm ((MulEquiv.symm_apply_eq _).2 (Subtype.ext ?_))
  simp [MulAut.conjNormal_apply, MonoidHom.ofInjective_apply, S.surjInvRightHom.inl_smul hS]

/-- **The transfer over a normal subgroup is equivariant.** Let `H` be a finite normal subgroup of
`G`. The transfer of the restricted extension of `H` takes conjugation by `e : E` on the inverse
image of `H` to the action on `M` of the image of `e` in `G`. -/
theorem InducesAction.transfer_restrict_conjNormal (hS : S.InducesAction) (H : Subgroup G)
    [H.Normal] [Finite H] (e : E) (x : H.comap S.rightHom) :
    (S.restrict H).transfer (MulAut.conjNormal e x) =
      S.rightHom e • (S.restrict H).transfer x := by
  have := Fintype.ofFinite H
  let σ := (S.restrict H).surjInvRightHom
  choose m hm using fun h : H ↦ (S.restrict H).exists_eq_inl_mul_of_rightHom_eq
    (e := σ h * x) (e' := σ (h * (S.restrict H).rightHom x)) (by simp)
  -- Compute the right-hand side with the section `σ` and the left-hand side with its conjugate.
  rw [σ.transfer_eq_prod hm, Finset.smul_prod']
  refine transfer_eq_prod_of_bijective (fun h ↦ MulAut.conjNormal e (σ h)) ?_
    (· * (S.restrict H).rightHom x) fun h ↦ ?_
  · simp only [restrict_rightHom_conjNormal, σ.rightHom_section]
    exact (MulAut.conjNormal (S.rightHom e)).bijective
  · rw [← inducesAction_iff.1 hS, ← conjNormal_restrict_inl, ← map_mul, ← map_mul, hm]

/-- Two elements of `E` with the same image in `G` have transfers that differ by a norm. -/
theorem InducesAction.exists_transfer_eq_prod_smul_mul [Fintype G] (hS : S.InducesAction) {e e' : E}
    (h : S.rightHom e = S.rightHom e') :
    ∃ m : M, S.transfer e = (∏ g : G, g • m) * S.transfer e' := by
  obtain ⟨m, rfl⟩ := S.exists_eq_inl_mul_of_rightHom_eq h
  exact ⟨m, by rw [map_mul, hS.transfer_inl]⟩

/-- **Extension of invariant homomorphisms.** Let `A` be a commutative group in which every element
has a unique `|G|`-th root. A homomorphism `M →* A` that is invariant under `G` extends to a unique
homomorphism `E →* A`. -/
theorem InducesAction.existsUnique_comp_inl_eq (hS : S.InducesAction) {A : Type*} [CommGroup A]
    (hA : Function.Bijective fun a : A ↦ a ^ Nat.card G) (φ : M →* A)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = φ m) : ∃! ψ : E →* A, ψ.comp S.inl = φ := by
  let e := MonoidHom.ofInjective S.inl_injective
  have key (ψ : E →* A) : ψ.comp S.inl.range.subtype = φ.comp e.symm.toMonoidHom ↔
      ψ.comp S.inl = φ := by
    rw [MonoidHom.ext_iff, MonoidHom.ext_iff, e.forall_congr_left]
    simp [e]
  rw [← S.index_range_inl] at hA
  refine (existsUnique_congr key).1 (MonoidHom.existsUnique_comp_subtype_eq hA _ fun x y ↦ ?_)
  obtain ⟨m, rfl⟩ := e.surjective y
  have hx : MulAut.conjNormal x (e m) = e (S.rightHom x • m) := Subtype.ext <| by
    rw [MulAut.conjNormal_apply, MonoidHom.ofInjective_apply, MonoidHom.ofInjective_apply,
      ← inducesAction_iff.1 hS, S.inl_conjAct_comm]
  simp [hx, hφ]

/-- The transfer as a homomorphism from the abelianization of `E` to the fixed points `Mᴳ`. -/
noncomputable def InducesAction.abelianizationTransfer [Finite G] (hS : S.InducesAction) :
    Group.Abelianization E →* FixedPoints.subgroup G M :=
  Group.Abelianization.lift (S.transfer.codRestrict _ fun e g ↦ hS.smul_transfer g e)

@[simp]
theorem InducesAction.coe_abelianizationTransfer_of [Finite G] (hS : S.InducesAction) (e : E) :
    (hS.abelianizationTransfer (Group.Abelianization.of e) : M) = S.transfer e := by
  rw [abelianizationTransfer, Group.Abelianization.lift_apply_of]
  exact congrArg Subtype.val (MonoidHom.codRestrict_apply S.transfer (FixedPoints.subgroup G M) _ e)

/-- If the transfer is injective on the abelianization, its kernel is the commutator subgroup. -/
theorem InducesAction.ker_transfer_eq_commutator [Finite G] (hS : S.InducesAction)
    (h : Function.Injective hS.abelianizationTransfer) : S.transfer.ker = commutator E := by
  ext e
  rw [MonoidHom.mem_ker, ← hS.coe_abelianizationTransfer_of, OneMemClass.coe_eq_one,
    map_eq_one_iff _ h, Group.Abelianization.of_eq_one_iff]

/-- If the transfer maps the abelianization onto the fixed points of `G` in the kernel, these are
the values of the transfer. -/
theorem InducesAction.range_transfer_eq_fixedPoints [Finite G] (hS : S.InducesAction)
    (h : Function.Surjective hS.abelianizationTransfer) :
    S.transfer.range = FixedPoints.subgroup G M := by
  refine le_antisymm ?_ fun m hm ↦ ?_
  · rintro _ ⟨e, rfl⟩ g
    exact hS.smul_transfer g e
  · obtain ⟨x, hx⟩ := h ⟨m, hm⟩
    obtain ⟨e, rfl⟩ := Group.Abelianization.surjective_of E x
    exact ⟨e, by rw [← hS.coe_abelianizationTransfer_of, hx]⟩

/-- If the transfer is injective on the abelianization, the transfer of `e` is a norm from the
kernel exactly when the image of `e` in the quotient lies in the commutator subgroup. -/
theorem InducesAction.exists_transfer_eq_prod_smul_iff [Fintype G] (hS : S.InducesAction)
    (h : Function.Injective hS.abelianizationTransfer) (e : E) :
    (∃ m : M, S.transfer e = ∏ g : G, g • m) ↔ S.rightHom e ∈ commutator G := by
  rw [← map_commutator_of_surjective S.rightHom_surjective, ← hS.ker_transfer_eq_commutator h]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨(S.inl m)⁻¹ * e, ?_, by simp⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hS.transfer_inl, hm, inv_mul_cancel]
  · rintro ⟨k, hk, hke⟩
    obtain ⟨m, hm⟩ := hS.exists_transfer_eq_prod_smul_mul hke.symm
    exact ⟨m, by rw [hm, MonoidHom.mem_ker.1 hk, mul_one]⟩

end GroupExtension
