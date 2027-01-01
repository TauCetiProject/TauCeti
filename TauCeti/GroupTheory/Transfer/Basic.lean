/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Transfer
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.GroupTheory.TransversalWord
public import TauCeti.GroupTheory.Coset.Basic

/-!
# Transitivity of the transfer homomorphism

Let `H` be a subgroup of finite index of a group `G` and let `ϕ : H →* A` be a homomorphism to a
commutative group. This file complements Mathlib's `MonoidHom.transfer` with the three structural
properties of the transfer `V_ϕ : G →* A`:

* it can be computed from any family of coset representatives indexed by a finite type, with any
  compatible labelling of the permutation action of `g`:
  `V_ϕ(g) = ∏ᵢ ϕ(t_{π i}⁻¹ g tᵢ)` whenever `g tᵢ H = t_{π i} H`;
* it is natural in the commutative target and along homomorphisms `G →* G'` whose range meets every
  coset of the subgroup of `G'`, in particular invariant under isomorphisms;
* it is **transitive**: for subgroups `K ≤ H ≤ G` with `K` of finite index, the transfer from `G`
  to `K` is the transfer from `G` to `H` followed by the transfer from `H` to `K`.

Finite indices that follow from the other hypotheses are not assumed: in the first property the
index of `H` is finite because the family is finite, the inverse image of a subgroup of finite index
has finite index, an isomorphism carries a subgroup of finite index to one of finite index, and in a
tower `K ≤ H` the index of `H` divides that of `K`.

## Main results

* `MonoidHom.transfer_eq_prod_of_bijective`: the transfer computed from an arbitrary indexed
  family of coset representatives.
* `MonoidHom.transfer_eq_prod_mul_of_bijective`: for a normal subgroup, the same with right
  multiplication of the representatives.
* `MonoidHom.transfer_eq_prod_mul_out`: for a normal subgroup, computation by right
  multiplication of quotient representatives, matching the factor-set convention.
* `MonoidHom.transfer_eq_prod_out`: computation with the chosen representatives `q.out`, as a
  product of the values at the cocycle `QuotientGroup.outCocycle`.
* `MonoidHom.transfer_comp`: the transfer is natural in the commutative target, and
  `MonoidHom.transfer_one`: the transfer of the trivial homomorphism is trivial.
* `MonoidHom.transfer_apply_of_surjective_mk`: the transfer is natural along homomorphisms whose
  range meets every coset of the subgroup, for instance surjections.
* `MonoidHom.transfer_apply_of_mulEquiv`: the transfer is invariant under an isomorphism of
  ambient groups carrying one subgroup onto the other.
* `MonoidHom.apply_transfer_eq_self_of_conj`: for a normal subgroup, an endomorphism of the
  target intertwining `ϕ` with a conjugation fixes the values of the transfer, and
  `MonoidHom.transfer_apply_of_mem`: on the subgroup, the transfer is the product of `ϕ` over the
  conjugates by quotient representatives.
* `MonoidHom.transfer_top`: the transfer to the improper subgroup `⊤` is `ϕ` itself.
* `MonoidHom.transfer_comp_subtype`: the transfer of the restriction of `ψ : G →* A` to `H` is
  `g ↦ ψ g ^ [G : H]`.
* `MonoidHom.existsUnique_comp_subtype_eq`: for a normal subgroup, a conjugation invariant `ϕ`
  extends uniquely to `G` if every element of the target has a unique `[G : H]`-th root.
* `MonoidHom.transfer_transfer`: transitivity of the transfer along a tower `K ≤ H ≤ G`.
* `MonoidHom.transfer_comp_ofInjective_symm_apply`: naturality of the transfer to the source of an
  injective homomorphism, along a homomorphism that meets every coset.
* `TauCeti.transfer_eq_prod_lWord`: computation with the transversal words used by
  cohomological corestriction.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §9.
-/

public section

namespace MonoidHom

open Subgroup Subgroup.leftTransversals
open QuotientGroup (mk_out_smul mk_mul_out_smul outCocycle)

variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*} [CommGroup A]

section

variable (ϕ : H →* A)

/-- The transfer computed from coset representatives indexed by a finite type: if `i ↦ f i H` is a
bijection onto `G ⧸ H` and `π` labels the action of `g`, in the sense that `g (f i) H = f (π i) H`,
then `transfer ϕ g = ∏ᵢ ϕ ((f (π i))⁻¹ g (f i))`. Unlike `transfer_def`, which is phrased with
a `LeftTransversal` indexed by `G ⧸ H` itself, the index type `ι` here is arbitrary; such a `π` is
automatically a permutation of `ι`. The index of `H` is finite because `ι` is. -/
theorem transfer_eq_prod_of_bijective {ι : Type*} [Fintype ι] (f : ι → G)
    (hf : Function.Bijective fun i ↦ (f i : G ⧸ H)) (g : G) (π : ι → ι)
    (hπ : ∀ i, (f (π i) : G ⧸ H) = (g * f i : G)) :
    haveI : H.FiniteIndex := @finiteIndex_of_finite_quotient _ _ H (.of_surjective _ hf.2)
    transfer ϕ g = ∏ i, ϕ ⟨(f (π i))⁻¹ * (g * f i), QuotientGroup.eq.mp (hπ i)⟩ := by
  have : H.FiniteIndex := @finiteIndex_of_finite_quotient _ _ H (.of_surjective _ hf.2)
  let σ := Equiv.ofBijective _ hf
  have hσ : ∀ q, ((f (σ.symm q) : G) : G ⧸ H) = q := Equiv.ofBijective_apply_symm_apply _ hf
  let _ := H.fintypeQuotientOfFiniteIndex
  have hgσ : ∀ i, σ (π i) = g • σ i := fun i ↦ by
    simpa [σ, Equiv.ofBijective_apply, MulAction.Quotient.smul_mk] using hπ i
  rw [transfer_def ϕ ⟨_, isComplement_range_left hσ⟩, diff]
  -- Reindex the product over `G ⧸ H` along the bijection `(g • ·) ∘ σ : ι → G ⧸ H`; the factor
  -- at `g • σ i` is matched with the one at `i` using `σ⁻¹ (g • σ i) = π i`.
  refine (Fintype.prod_bijective _ ((MulAction.bijective g).comp σ.bijective) _ _ fun i ↦ ?_).symm
  simp [smul_apply_eq_smul_apply_inv_smul, IsComplement.leftQuotientEquiv_apply hσ,
    σ.symm_apply_eq.mpr (hgσ i).symm]

/-- For a normal subgroup `H`, the transfer computed by multiplying coset representatives on the
right: if `i ↦ f i H` is a bijection onto `G ⧸ H` and `π` labels the action of `g`, in the sense
that `f (π i) H = f i g H`, then `transfer ϕ g = ∏ᵢ ϕ (f i g (f (π i))⁻¹)`. -/
theorem transfer_eq_prod_mul_of_bijective [H.Normal] {ι : Type*} [Fintype ι] (f : ι → G)
    (hf : Function.Bijective fun i ↦ (f i : G ⧸ H)) (g : G) (π : ι → ι)
    (hπ : ∀ i, (f (π i) : G ⧸ H) = (f i * g : G)) :
    haveI : H.FiniteIndex := @finiteIndex_of_finite_quotient _ _ H (.of_surjective _ hf.2)
    transfer ϕ g = ∏ i, ϕ ⟨f i * g * (f (π i))⁻¹, (QuotientGroup.eq_one_iff _).1 <| by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hπ, mul_inv_cancel]⟩ := by
  have hinj : Function.Injective π := fun i j h ↦ hf.1 <| by
    have h := (hπ i).symm.trans ((congrArg (fun i ↦ (f i : G ⧸ H)) h).trans (hπ j))
    simpa only [QuotientGroup.mk_mul, mul_left_inj] using h
  let e : ι ≃ ι := .ofBijective π (Finite.injective_iff_bijective.1 hinj)
  have he (i : ι) : π (e.symm i) = i := e.apply_symm_apply i
  have hf' : Function.Bijective fun i ↦ (((f i)⁻¹ : G) : G ⧸ H) :=
    (Equiv.inv (G ⧸ H)).bijective.comp hf
  -- Use the inverse representatives as a left transversal, then reindex by `π`.
  rw [transfer_eq_prod_of_bijective ϕ (fun i ↦ (f i)⁻¹) hf' g e.symm fun i ↦ by
    have h := hπ (e.symm i)
    rw [he, QuotientGroup.mk_mul] at h
    rw [QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, mul_inv_rev,
      mul_inv_cancel_left]]
  refine Fintype.prod_equiv e.symm _ _ fun i ↦ congrArg ϕ (Subtype.ext ?_)
  simp only [he, inv_inv, mul_assoc]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- For a normal finite-index subgroup, the transfer may be computed by multiplying on the
right of quotient representatives. This convention makes the transfer of a representative the
product of the corresponding factor-set values. -/
theorem transfer_eq_prod_mul_out [H.Normal] [H.FiniteIndex] (g : G) :
    transfer ϕ g = ∏ q : G ⧸ H,
      ϕ ⟨q.out * g * (q * (g : G ⧸ H)).out⁻¹, by
        apply (QuotientGroup.eq_one_iff _).mp
        simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩ :=
  transfer_eq_prod_mul_of_bijective ϕ (fun q : G ⧸ H ↦ q.out) (by simp) g (· * (g : G ⧸ H))
    fun q ↦ by simp [QuotientGroup.mk_mul]

/-- The transfer of `ϕ` at `g` is the product of `ϕ` at the cocycle `outCocycle g q`, the element
of `H` with `g * q.out = (g • q).out * outCocycle g q`, over the cosets `q`. -/
theorem transfer_eq_prod_out [H.FiniteIndex] [Fintype (G ⧸ H)] (g : G) :
    transfer ϕ g = ∏ q : G ⧸ H, ϕ (outCocycle g q) := by
  rw [transfer_eq_prod_of_bijective ϕ _ (by simp) g _ (mk_out_smul g)]
  exact Fintype.prod_congr _ _ fun q ↦ congrArg ϕ (Subtype.ext (by simp [mul_assoc]))

/-- The transfer is natural in the commutative target. -/
@[simp]
theorem transfer_comp [H.FiniteIndex] {B : Type*} [CommGroup B] (χ : A →* B) :
    transfer (χ.comp ϕ) = χ.comp (transfer ϕ) := by
  -- Compute both sides with the same transversal; `χ` then commutes with the product.
  ext
  simp [transfer_eq_prod_out]

/-- **The transfer is natural along homomorphisms that meet every coset.** Let `H'` be a subgroup of
finite index of `G'`, let `f : G →* G'` be a homomorphism whose range meets every coset of `H'`, for
instance a surjective one, and let `H` be the inverse image of `H'` (which then also has finite
index). If `ϕ : H →* A` is `ϕ' : H' →* A` composed with `f`, then
`transfer ϕ g = transfer ϕ' (f g)`. -/
theorem transfer_apply_of_surjective_mk {G' : Type*} [Group G'] {f : G →* G'} {H' : Subgroup G'}
    [H'.FiniteIndex] (hf : Function.Surjective fun g ↦ (f g : G' ⧸ H'))
    (hH : ∀ g, f g ∈ H' ↔ g ∈ H) (ϕ' : H' →* A)
    (hϕ : ∀ h : H, ϕ' ⟨f h, (hH h).2 h.property⟩ = ϕ h) (g : G) :
    haveI : H.FiniteIndex := (Subgroup.ext hH : H'.comap f = H) ▸ inferInstance
    transfer ϕ g = transfer ϕ' (f g) := by
  obtain rfl : H'.comap f = H := Subgroup.ext hH
  let _ := H'.fintypeQuotientOfFiniteIndex
  -- A family of representatives in `G` for the cosets of `H'` also represents the cosets of `H`.
  let e := TauCeti.QuotientGroup.congrComapOfSurjectiveMk f H' hf
  have he (x : G) : e x = (f x : G' ⧸ H') :=
    TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk f H' hf x
  let s (q : G' ⧸ H') : G := (e.symm q).out
  have hs (q : G' ⧸ H') : (s q : G ⧸ H'.comap f) = e.symm q := QuotientGroup.out_eq' _
  have hfs (q : G' ⧸ H') : (f (s q) : G' ⧸ H') = q := by rw [← he, hs, e.apply_symm_apply]
  have hπ (q : G' ⧸ H') : (f (s (f g • q)) : G' ⧸ H') = (f g * f (s q) : G') := by
    rw [hfs, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, hfs]
  rw [transfer_eq_prod_of_bijective ϕ s (by simpa only [hs] using e.symm.bijective) g (f g • ·)
      fun q ↦ e.injective (by rw [he, he, hπ, map_mul]),
    transfer_eq_prod_of_bijective ϕ' (fun q ↦ f (s q))
      (by simp only [hfs]; exact Function.bijective_id) (f g) (f g • ·) hπ]
  exact Fintype.prod_congr _ _ fun q ↦ by simp [← hϕ]

/-- The transfer is invariant under an isomorphism `e : G ≃* G'` carrying `H` onto `H'` (which
then also has finite index): if `ϕ' : H' →* A` corresponds to `ϕ : H →* A` along `e`, then
`transfer ϕ' (e g) = transfer ϕ g`. -/
theorem transfer_apply_of_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') {H' : Subgroup G'}
    [H.FiniteIndex] (he : H.map (e : G →* G') = H') (ϕ' : H' →* A)
    (hϕ : ∀ h : H, ϕ' ⟨e h, he ▸ mem_map_of_mem _ h.property⟩ = ϕ h) (g : G) :
    haveI := (he ▸ Subgroup.FiniteIndex.map_of_surjective (f := (e : G →* G')) H
        e.surjective : H'.FiniteIndex)
    transfer ϕ' (e g) = transfer ϕ g :=
  haveI := (he ▸ Subgroup.FiniteIndex.map_of_surjective (f := (e : G →* G')) H
    e.surjective : H'.FiniteIndex)
  (transfer_apply_of_surjective_mk ϕ (f := (e : G →* G'))
    (QuotientGroup.mk_surjective.comp e.surjective)
    (fun _ ↦ he ▸ mem_map_iff_mem e.injective) ϕ' hϕ g).symm

/-- The transfer of the trivial homomorphism is trivial. -/
@[simp]
theorem transfer_one [H.FiniteIndex] : transfer (1 : H →* A) = 1 := by
  ext
  simp [transfer_eq_prod_out]

/-- **Conjugation invariance of the transfer.** For a normal subgroup `H` and `a : G`, an
endomorphism `χ` of `A` that intertwines `ϕ` with conjugation by `a` on `H` fixes every value of
the transfer of `ϕ`. -/
theorem apply_transfer_eq_self_of_conj [H.Normal] [H.FiniteIndex] (a : G) (χ : A →* A)
    (hχ : ∀ h : H, χ (ϕ h) = ϕ (MulAut.conjNormal a h)) (g : G) :
    χ (transfer ϕ g) = transfer ϕ g := by
  have he : H.map (MulAut.conj a⁻¹).toMonoidHom = H := Subgroup.Normal.map_conj_eq H a⁻¹
  -- `χ ∘ ϕ` corresponds to `ϕ` along conjugation by `a⁻¹`, and the transfer to the commutative
  -- group `A` takes the same value on `g` and on its conjugates.
  have key := transfer_apply_of_mulEquiv ϕ (MulAut.conj a⁻¹) he (χ.comp ϕ) (fun h ↦ ?_) g
  · simpa only [transfer_comp, comp_apply, map_inv, MulAut.conj_inv_apply, map_mul,
      inv_mul_cancel_comm] using key
  · rw [comp_apply, hχ]
    exact congrArg ϕ (Subtype.ext (by simp [MulAut.conjNormal_apply, mul_assoc]))

/-- **On a normal subgroup the transfer is the norm.** For a normal subgroup `H` and `h ∈ H`, the
transfer of `ϕ` at `h` is the product of `ϕ` at the conjugates of `h` by the representatives
`q.out` of the cosets `q ∈ G ⧸ H`. -/
theorem transfer_apply_of_mem [H.Normal] [H.FiniteIndex] (h : H) :
    transfer ϕ h = ∏ q : G ⧸ H, ϕ (MulAut.conjNormal q.out h) := by
  rw [transfer_eq_prod_mul_out]
  refine Finset.prod_congr rfl fun q _ ↦ congrArg ϕ (Subtype.ext ?_)
  simp [MulAut.conjNormal_apply, (QuotientGroup.eq_one_iff (h : G)).mpr h.property]

/-- The transfer to the improper subgroup `⊤ ≤ G` is `ϕ` itself, read on `G`. -/
@[simp]
theorem transfer_top (ϕ : (⊤ : Subgroup G) →* A) (g : G) : transfer ϕ g = ϕ ⟨g, mem_top g⟩ := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have hbij : Function.Bijective fun _ : Unit ↦ ((1 : G) : G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun q ↦ ⟨(), Subsingleton.elim _ _⟩⟩
  rw [transfer_eq_prod_of_bijective ϕ (fun _ : Unit ↦ (1 : G)) hbij g _root_.id
    (fun _ ↦ Subsingleton.elim _ _)]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, inv_one, one_mul, mul_one,
    Finset.prod_singleton]

end

/-- **The transfer of a restriction is a power.** For a homomorphism `ψ : G →* A`, the transfer
of its restriction to a finite-index subgroup `H` sends `g` to `ψ g ^ [G : H]`. -/
@[simp]
theorem transfer_comp_subtype [H.FiniteIndex] (ψ : G →* A) (g : G) :
    transfer (ψ.comp H.subtype) g = ψ g ^ H.index := by
  classical
  let := H.fintypeQuotientOfFiniteIndex
  rw [transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  simp only [comp_apply, coe_subtype, map_mul, map_inv, map_pow, inv_mul_cancel_comm,
    Finset.prod_pow_eq_pow_sum, ← index_eq_sum_minimalPeriod H g]

/-- **Extension of invariant homomorphisms.** Let `H` be a normal subgroup and let `A` be a
commutative group in which every element has a unique `[G : H]`-th root. A homomorphism `H →* A`
that is invariant under conjugation by `G` extends to a unique homomorphism `G →* A`. If the index
is infinite, it is `0` by convention, and then `A` is trivial. -/
theorem existsUnique_comp_subtype_eq [H.Normal]
    (hA : Function.Bijective fun a : A ↦ a ^ H.index) (ϕ : H →* A)
    (hϕ : ∀ (g : G) (h : H), ϕ (MulAut.conjNormal g h) = ϕ h) :
    ∃! ψ : G →* A, ψ.comp H.subtype = ϕ := by
  obtain h0 | h0 := eq_or_ne H.index 0
  · have : Subsingleton A := ⟨fun a b ↦ hA.1 (by simp [h0])⟩
    exact ⟨1, MonoidHom.ext fun _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : H.FiniteIndex := ⟨h0⟩
  -- The extension is the `[G : H]`-th root of the transfer of `ϕ`.
  let r : A ≃* A := .ofBijective (powMonoidHom H.index) hA
  have hr (a : A) : r a = a ^ H.index :=
    (MulEquiv.ofBijective_apply _ _ a).trans (powMonoidHom_apply _ a)
  refine ⟨r.symm.toMonoidHom.comp (transfer ϕ), MonoidHom.ext fun h ↦ ?_, ?_⟩
  · refine (MulEquiv.symm_apply_eq r).2 ?_
    simp [hr, transfer_apply_of_mem, hϕ, Subgroup.index_eq_card, Fintype.card_eq_nat_card]
  · rintro ψ rfl
    exact MonoidHom.ext fun g ↦ ((MulEquiv.symm_apply_eq r).2 (by simp [hr])).symm

/-- **Transitivity of the transfer.** For subgroups `K ≤ H ≤ G` with `K` of finite index (so that
`H` has finite index too), the transfer from `G` to `K` is the transfer from `G` to `H` of the
transfer from `H` to `K`; the inner transfer is that of `ϕ` viewed on `K.subgroupOf H` via
`subgroupOfEquivOfLe`. -/
@[simp]
theorem transfer_transfer {K : Subgroup G} (hKH : K ≤ H) [K.FiniteIndex] (ϕ : K →* A) :
    haveI := finiteIndex_of_le hKH
    transfer (transfer (ϕ.comp (subgroupOfEquivOfLe hKH : K.subgroupOf H →* K))) =
      transfer ϕ := by
  have := finiteIndex_of_le hKH
  let _ := H.fintypeQuotientOfFiniteIndex
  let _ := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  ext g
  -- Compute the transfer to `K` with the representatives `p.out * k.out`, on which `g` acts by
  -- `(p, k) ↦ (g • p, outCocycle g p • k)`.
  rw [transfer_eq_prod_out, transfer_eq_prod_of_bijective ϕ _ (mk_out_mul_out_bijective hKH) g
    (fun i ↦ (g • i.1, outCocycle g i.1 • i.2)) fun _ ↦ by simp [mk_mul_out_smul, mul_assoc],
    Fintype.prod_prod_type]
  -- Expanding each inner transfer, the two double products agree term by term.
  simp only [transfer_eq_prod_out, MonoidHom.comp_apply]
  refine Fintype.prod_congr _ _ fun p ↦ Fintype.prod_congr _ _ fun k ↦ congrArg ϕ (Subtype.ext ?_)
  -- `subgroupOfEquivOfLe_apply_coe` reads off the underlying element of `G`.
  simp [mul_assoc]

/-- **The transfer to the source of an injective homomorphism is natural.** Let `α : H →* G` and
`α' : H' →* G'` be injective, the image of `α'` having finite index, and let `f : G →* G'` be a
homomorphism whose range meets every coset of the image of `α'` and for which the image of `α` is
the inverse image of that of `α'` (hence of finite index too). If `ϕ : H →* A` and `ϕ' : H' →* A`
correspond to each other along `f`, then so do their transfers to `G` and to `G'`. -/
theorem transfer_comp_ofInjective_symm_apply {H H' G' : Type*} [Group H] [Group H'] [Group G']
    {α : H →* G} (hα : Function.Injective α) {α' : H' →* G'} (hα' : Function.Injective α')
    [α'.range.FiniteIndex] {f : G →* G'} (hf : Function.Surjective fun g ↦ (f g : G' ⧸ α'.range))
    (hH : ∀ g, f g ∈ α'.range ↔ g ∈ α.range) {ϕ : H →* A} {ϕ' : H' →* A}
    (hϕ : ∀ x y, f (α x) = α' y → ϕ' y = ϕ x) (g : G) :
    haveI : α.range.FiniteIndex := (Subgroup.ext hH : α'.range.comap f = α.range) ▸ inferInstance
    transfer (ϕ.comp (ofInjective hα).symm.toMonoidHom) g =
      transfer (ϕ'.comp (ofInjective hα').symm.toMonoidHom) (f g) :=
  transfer_apply_of_surjective_mk _ hf hH _ (fun h ↦ hϕ _ _ (by simp)) g

end MonoidHom

namespace TauCeti

variable {G A : Type*} [Group G] [CommGroup A] {U : Subgroup G} [U.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The transfer is the product of the images of the transversal words, for any transversal.
The index convention is the one used by cohomological corestriction. -/
theorem transfer_eq_prod_lWord (t : G ⧸ U → G)
    (ht : ∀ q : G ⧸ U, (QuotientGroup.mk (t q) : G ⧸ U) = q)
    (φ : U →* A) (g : G) :
    MonoidHom.transfer φ g = ∏ q : G ⧸ U, φ ⟨lWord U t q g, lWord_mem U t ht q g⟩ := by
  have htbij : Function.Bijective fun q : G ⧸ U => (t q : G ⧸ U) :=
    ⟨fun _ _ h => by simpa only [ht] using h, fun q => ⟨q, ht q⟩⟩
  have hπ : ∀ q : G ⧸ U, (t (g • q) : G ⧸ U) = (g * t q : G) := by
    intro q
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, ht, ht]
  rw [MonoidHom.transfer_eq_prod_of_bijective φ t htbij g (g • ·) hπ]
  calc
    _ = ∏ q : G ⧸ U, φ ⟨lWord U t (g • q) g, lWord_mem U t ht (g • q) g⟩ := by
      apply Finset.prod_congr rfl
      intro q _
      congr 1
      apply Subtype.ext
      simp [lWord_def, mul_assoc]
    _ = ∏ q : G ⧸ U, φ ⟨lWord U t q g, lWord_mem U t ht q g⟩ :=
      Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)

end TauCeti
