/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.IsKerConj
public import TauCeti.GroupTheory.GroupExtension.Transfer.Basic
public import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction
import TauCeti.GroupTheory.GroupExtension.Cohomology.Hom
import TauCeti.GroupTheory.GroupExtension.Cohomology.Map
import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import TauCeti.GroupTheory.GroupExtension.Pushout

/-!
# Homomorphisms of group extensions given by the transfer

Let `1 → M → E → G → 1` and `1 → A → E' → Q → 1` be extensions with abelian kernels, let
`q : G →* Q` have finite kernel `H`, and let `i : A →* M` be a homomorphism. The inverse image of
`H` in `E` is an extension of `H` by `M`, so it has a transfer to `M`. A homomorphism `φ : E →* E'`
over `q` is a *transfer homomorphism* if on this inverse image it is the transfer, read in `A`
through `i`. On `M` it is then the norm `m ↦ ∏ h : H, h • m`.

Suppose that `q` is surjective, and that `i` is injective and equivariant along `q`. If the image of
`i` contains the elements of `M` fixed by `H`, then a transfer homomorphism exists as soon as the
class of `E'` inflates to `|H|` times the class of `E` and inflation is injective on `H²`. It is
unique up to conjugation by `A` if `H¹(Q, A) = 0`. These are the hypotheses that the
fundamental classes of a class formation satisfy, and transfer homomorphisms are the transition maps
`W_{M/K} → W_{L/K}` between the relative Weil groups of a tower `K ⊆ L ⊆ M`.

## Main definitions

* `GroupExtension.IsTransferHom`: the predicate that a homomorphism is a transfer homomorphism.

## Main results

* `GroupExtension.exists_isTransferHom`: existence.
* `GroupExtension.IsTransferHom.conj`, `GroupExtension.IsTransferHom.isKerConj`: uniqueness up
  to conjugation by the kernel.
* `GroupExtension.IsTransferHom.ker_eq`: the kernel is that of the transfer.
* `GroupExtension.IsTransferHom.apply_eq_inl_iff_of_comp_inl_eq`: the values on an extension
  identified with the inverse image of `ker q`.
* `GroupExtension.IsTransferHom.surjective`: a criterion for surjectivity.
* `GroupExtension.IsTransferHom.map_eq_prod_smul`: on the kernel it is the norm.
* `GroupExtension.IsTransferHom.id`, `GroupExtension.IsTransferHom.comp`: the identity is a transfer
  homomorphism, and transitivity, for `q` surjective.
* `GroupExtension.IsTransferHom.of_injective`: restriction to subgroups of the quotients.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XIII (group extensions) and Chapter XV (Weil
  groups).
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

open groupCohomology TauCeti TauCeti.GroupExtension

namespace GroupExtension

section Basic

variable {M E G A E' Q B E'' R : Type*} [CommGroup M] [Group E] [Group G] [CommGroup A] [Group E']
  [Group Q] [CommGroup B] [Group E''] [Group R]

/-- Let `S` be an extension of `G` by `M` and `T` an extension of `Q` by `A`. Let `q : G →* Q` be a
homomorphism with finite kernel `H`, and let `i : A →* M` be a homomorphism. A homomorphism `φ`
between the middle groups is a **transfer homomorphism** if it lies over `q`, and if on the inverse
image of `H` it is the transfer to `M`, read in `A` through `i`. -/
structure IsTransferHom (S : GroupExtension M E G) (T : GroupExtension A E' Q) (q : G →* Q)
    (i : A →* M) [Finite q.ker] (φ : E →* E') : Prop where
  /-- `φ` lies over `q`. -/
  rightHom_comp : T.rightHom.comp φ = q.comp S.rightHom
  /-- On the inverse image of the kernel of `q`, `φ` is the transfer. -/
  map_eq_transfer : ∀ (x : q.ker.comap S.rightHom) (a : A), φ x = T.inl a →
    i a = (S.restrict q.ker).transfer x

namespace IsTransferHom

variable {S : GroupExtension M E G} {T : GroupExtension A E' Q} {U : GroupExtension B E'' R}
  {q : G →* Q} {r : Q →* R} {i : A →* M} {j : B →* A} [Finite q.ker] {φ φ' : E →* E'}
  {ψ : E' →* E''}

/-- A transfer homomorphism lies over `q`. -/
theorem rightHom_apply (h : S.IsTransferHom T q i φ) (e : E) :
    T.rightHom (φ e) = q (S.rightHom e) :=
  DFunLike.congr_fun h.rightHom_comp e

/-- A transfer homomorphism sends the inverse image of `ker q` into `A`, and its value there is the
transfer. -/
theorem exists_eq_inl (h : S.IsTransferHom T q i φ) (x : q.ker.comap S.rightHom) :
    ∃ a, φ x = T.inl a ∧ i a = (S.restrict q.ker).transfer x := by
  obtain ⟨a, ha⟩ := T.rightHom_eq_one_iff.1 ((h.rightHom_apply x).trans x.property)
  exact ⟨a, ha.symm, h.map_eq_transfer x a ha.symm⟩

/-- If `i` is injective, a transfer homomorphism is determined on the inverse image of `ker q` by
the transfer. -/
theorem apply_eq_inl_iff (h : S.IsTransferHom T q i φ) (hi : Function.Injective i)
    (x : q.ker.comap S.rightHom) (a : A) :
    φ x = T.inl a ↔ i a = (S.restrict q.ker).transfer x := by
  refine ⟨h.map_eq_transfer x a, fun ha ↦ ?_⟩
  obtain ⟨b, hb, hb'⟩ := h.exists_eq_inl x
  rw [hb, hi (ha.trans hb'.symm)]

/-- If `i` is injective, the kernel of a transfer homomorphism is the kernel of the transfer on the
inverse image of `ker q`. -/
theorem ker_eq (h : S.IsTransferHom T q i φ) (hi : Function.Injective i) :
    φ.ker = (S.restrict q.ker).transfer.ker.map (q.ker.comap S.rightHom).subtype := by
  ext e
  have hx (x : q.ker.comap S.rightHom) : φ x = 1 ↔ (S.restrict q.ker).transfer x = 1 := by
    rw [← map_one T.inl, h.apply_eq_inl_iff hi, map_one, eq_comm]
  refine ⟨fun he ↦ ?_, ?_⟩
  · have hq : e ∈ q.ker.comap S.rightHom := by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker, ← h.rightHom_apply, MonoidHom.mem_ker.1 he,
        map_one]
    exact ⟨⟨e, hq⟩, (hx ⟨e, hq⟩).1 he, rfl⟩
  · rintro ⟨x, hx', rfl⟩
    exact (hx x).2 hx'

/-- **A transfer homomorphism on an extension of `ker q`.** Let `ρ` be a morphism of extensions from
an extension `S₁` of `G₁` that is the identity on the kernel `M` and lies over an injective
homomorphism with image `ker q`. If `i` is injective, a transfer homomorphism is determined after
`ρ` by the transfer of `S₁`. This is `apply_eq_inl_iff` for an extension isomorphic to the inverse
image of `ker q`. -/
theorem apply_eq_inl_iff_of_comp_inl_eq (h : S.IsTransferHom T q i φ) (hi : Function.Injective i)
    {E₁ G₁ : Type*} [Group E₁] [Group G₁] [Finite G₁] {S₁ : GroupExtension M E₁ G₁} {p : G₁ →* G}
    (hp : Function.Injective p) (hpq : p.range = q.ker) {ρ : E₁ →* E} (hinl : ρ.comp S₁.inl = S.inl)
    (hright : S.rightHom.comp ρ = p.comp S₁.rightHom) (e : E₁) (a : A) :
    φ (ρ e) = T.inl a ↔ i a = S₁.transfer e := by
  have he (e : E₁) : ρ e ∈ q.ker.comap S.rightHom :=
    hpq.le ⟨S₁.rightHom e, (DFunLike.congr_fun hright e).symm⟩
  refine (h.apply_eq_inl_iff hi ⟨ρ e, he e⟩ a).trans (iff_of_eq (congrArg _ ?_))
  exact transfer_apply_of_bijective (S := S.restrict q.ker)
    (p := p.codRestrict q.ker fun g ↦ hpq.le ⟨g, rfl⟩)
    ⟨fun _ _ hg ↦ hp (congrArg Subtype.val hg),
      fun g ↦ (hpq.ge g.property).imp fun _ ↦ Subtype.ext⟩
    (ρ := ρ.codRestrict _ he) (MonoidHom.ext fun m ↦ Subtype.ext <|
      (DFunLike.congr_fun hinl m).trans (S.restrict_inl q.ker m).symm)
    (MonoidHom.ext fun e ↦ Subtype.ext <|
      (S.restrict_rightHom q.ker _).trans (DFunLike.congr_fun hright e)) e

/-- If `i` is injective and `q` is surjective, a transfer homomorphism is surjective as soon as the
transfer of the inverse image of `ker q` takes every value in the image of `i`. -/
theorem surjective (h : S.IsTransferHom T q i φ) (hi : Function.Injective i)
    (hq : Function.Surjective q) (hr : i.range ≤ (S.restrict q.ker).transfer.range) :
    Function.Surjective φ := fun e' ↦ by
  obtain ⟨e, he⟩ := (hq.comp S.rightHom_surjective) (T.rightHom e')
  have hker : T.rightHom ((φ e)⁻¹ * e') = 1 := by
    rw [map_mul, map_inv, h.rightHom_apply, ← he, Function.comp_apply, inv_mul_cancel]
  obtain ⟨a, ha⟩ := T.rightHom_eq_one_iff.1 hker
  obtain ⟨x, hx⟩ := hr ⟨a, rfl⟩
  exact ⟨e * x, by rw [map_mul, (h.apply_eq_inl_iff hi x a).2 hx.symm, ha, mul_inv_cancel_left]⟩

/-- **On the kernel a transfer homomorphism is the norm of `ker q`.** -/
theorem map_eq_prod_smul [MulDistribMulAction G M] [Fintype q.ker] (h : S.IsTransferHom T q i φ)
    (hS : S.InducesAction) {m : M} {a : A} (ha : φ (S.inl m) = T.inl a) :
    i a = ∏ g : q.ker, (g : G) • m := by
  have := h.map_eq_transfer ((S.restrict q.ker).inl m) a (by rwa [restrict_inl])
  rw [this, (hS.restrict q.ker).transfer_inl]
  exact Finset.prod_congr rfl fun g _ ↦ Subgroup.smul_def g m

/-- A transfer homomorphism followed by the conjugation by an element of `A` is a transfer
homomorphism. -/
theorem conj (h : S.IsTransferHom T q i φ) (a : A) :
    S.IsTransferHom T q i ((MulAut.conj (T.inl a)).toMonoidHom.comp φ) := by
  refine ⟨MonoidHom.ext fun e ↦ by simp [h.rightHom_apply], fun x b hb ↦ ?_⟩
  obtain ⟨c, hc, hic⟩ := h.exists_eq_inl x
  have : T.inl b = T.inl c := by
    rw [← hb, MonoidHom.comp_apply, hc, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_mul,
      ← map_inv, ← map_mul, mul_inv_cancel_comm]
  rw [T.inl_injective this, hic]

/-- **Uniqueness of transfer homomorphisms.** If `i` is injective, `q` is surjective and every
`1`-cocycle of `Q` with values in `A` is a coboundary, then two transfer homomorphisms differ by the
conjugation by an element of `A`. -/
theorem isKerConj [MulDistribMulAction Q A] (h : S.IsTransferHom T q i φ)
    (h' : S.IsTransferHom T q i φ') (hi : Function.Injective i) (hq : Function.Surjective q)
    (hT : T.InducesAction) (hA : ∀ u : Q → A, IsMulCocycle₁ u → IsMulCoboundary₁ u) :
    T.IsKerConj φ' φ := by
  have hsurj : Function.Surjective (q.comp S.rightHom) := hq.comp S.rightHom_surjective
  -- Both homomorphisms are the transfer on the kernel of `E → Q`, and `E` is an extension of `Q` by
  -- this kernel.
  refine hT.isKerConj_of_comp_inl_eq (S := ofSurjective hsurj) (MonoidHom.id Q)
    (fun _ _ ↦ rfl) hA φ φ' ?_ (h.rightHom_comp.trans (ofSurjective_rightHom hsurj).symm)
    (h'.rightHom_comp.trans (ofSurjective_rightHom hsurj).symm)
  rw [ofSurjective_inl]
  ext x
  obtain ⟨a, ha, hia⟩ := h.exists_eq_inl ⟨x, x.property⟩
  exact ha.trans ((h'.apply_eq_inl_iff hi ⟨x, x.property⟩ a).2 hia).symm

variable (S) in
/-- The identity is a transfer homomorphism over the identity. -/
theorem id [Finite (MonoidHom.id G).ker] :
    S.IsTransferHom S (MonoidHom.id G) (MonoidHom.id M) (MonoidHom.id E) := by
  refine ⟨(MonoidHom.comp_id _).trans (MonoidHom.id_comp _).symm, fun x a ha ↦ ?_⟩
  -- The kernel of the identity is trivial, so `1` represents its only element.
  refine ((transfer_eq_prod_of_bijective (S := S.restrict _) (fun _ : Unit ↦ 1)
    ⟨fun _ _ _ ↦ rfl, fun g ↦ ⟨(), Subtype.ext ?_⟩⟩ _root_.id (m := fun _ ↦ a) fun _ ↦
      Subtype.ext ?_).trans (Fintype.prod_unique _)).symm
  · rw [map_one, Subgroup.coe_one]
    exact (MonoidHom.mem_ker.1 g.property).symm
  · rw [one_mul, mul_one, restrict_inl]
    exact ha

/-- **Transitivity.** If `q` is surjective, the composite of a transfer homomorphism over `q` and a
transfer homomorphism over `r` is a transfer homomorphism over `r ∘ q`. -/
theorem comp [Finite r.ker] [Finite (r.comp q).ker] (h' : T.IsTransferHom U r j ψ)
    (h : S.IsTransferHom T q i φ) (hq : Function.Surjective q) :
    S.IsTransferHom U (r.comp q) (i.comp j) (ψ.comp φ) := by
  refine ⟨by rw [← MonoidHom.comp_assoc, h'.rightHom_comp, MonoidHom.comp_assoc, h.rightHom_comp,
    MonoidHom.comp_assoc], fun x b hb ↦ ?_⟩
  have := Fintype.ofFinite r.ker
  -- representatives of the elements of `ker r` in `E`
  choose σ hσ using fun k : r.ker ↦ (hq.comp S.rightHom_surjective) k
  have hσ (k : r.ker) : q (S.rightHom (σ k)) = k := hσ k
  let x' : r.ker.comap T.rightHom := ⟨φ x, by
    rw [Subgroup.mem_comap, h.rightHom_apply]
    exact x.property⟩
  let y : r.ker := (T.restrict r.ker).rightHom x'
  have hy : (y : Q) = q (S.rightHom x) := (T.restrict_rightHom r.ker x').trans (h.rightHom_apply _)
  -- the factor of `x` at the representative `σ k`, in the kernel of `E → Q`
  let z (k : r.ker) : q.ker.comap S.rightHom := ⟨σ k * x * (σ (k * y))⁻¹, by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
      hσ, hσ, Subgroup.coe_mul, hy, mul_inv_cancel]⟩
  have hz (k : r.ker) : (z k : E) * σ (k * y) = σ k * x := inv_mul_cancel_right _ _
  choose a ha hia using fun k ↦ h.exists_eq_inl (z k)
  -- the elements `φ (σ k)` represent the elements of `ker r` in the middle group of `T`
  let τ : (T.restrict r.ker).Section :=
    { toFun := fun k ↦ ⟨φ (σ k), by
        rw [Subgroup.mem_comap, h.rightHom_apply, hσ]
        exact k.property⟩
      rightInverse_rightHom := fun k ↦ Subtype.ext <| by
        rw [restrict_rightHom, h.rightHom_apply, hσ] }
  have hτσ (k) : (τ k : E') = φ (σ k) := by rw [Section.coe_mk]
  have hτ : (T.restrict r.ker).transfer x' = ∏ k, a k :=
    τ.transfer_eq_prod fun k ↦ Subtype.ext <| by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, restrict_inl, ← ha, hτσ, hτσ, ← map_mul, ← map_mul,
        hz]
  rw [MonoidHom.comp_apply, h'.map_eq_transfer x' b hb, hτ, map_prod,
    transfer_restrict_ker_comp q r σ hσ x y z hz]
  exact Fintype.prod_congr _ _ hia

/-- **A transfer homomorphism commutes with the transfers to the kernels.** If `φ : E → E'` is a
transfer homomorphism over a surjection `q : G → Q` along `i : A → M`, then the transfer `E → M` is
`φ` followed by the transfer `E' → A` and by `i`. -/
theorem map_transfer [Finite G] [Finite Q] (h : S.IsTransferHom T q i φ)
    (hq : Function.Surjective q) (e : E) : i (T.transfer (φ e)) = S.transfer e := by
  -- `T.transfer` is a transfer homomorphism onto the extension of the trivial group by `A`.
  let U : GroupExtension A A Unit :=
    { inl := MonoidHom.id A
      rightHom := 1
      inl_injective := Function.injective_id
      range_inl_eq_ker_rightHom := by ext; simp
      rightHom_surjective := fun _ ↦ ⟨1, rfl⟩ }
  have hT : T.IsTransferHom U 1 (MonoidHom.id A) T.transfer :=
    ⟨rfl, fun x a hx ↦ by
      rw [transfer_restrict_of_eq_top (MonoidHom.ker_one)]; exact hx.symm⟩
  have key := (hT.comp h hq).map_eq_transfer ⟨e, by simp⟩ (T.transfer (φ e)) rfl
  rwa [transfer_restrict_of_eq_top (by ext; simp)] at key

/-- **Restriction of transfer homomorphisms to subgroups of the quotients.** Let `ρ` and `ρ'` be
morphisms from extensions `S₁` and `T₁` to `S` and `T` that are the identity on the kernels and lie
over injective homomorphisms `p : G₁ →* G` and `p' : Q₁ →* Q`. Let `q₁ : G₁ →* Q₁` be the
restriction of `q : G →* Q`, that is `p' ∘ q₁ = q ∘ p`, and suppose that the image of `p` contains
the kernel of `q`. If a transfer homomorphism `φ` from `S` to `T` over `q` restricts to `φ₁`, that
is `ρ' ∘ φ₁ = φ ∘ ρ`, then `φ₁` is a transfer homomorphism from `S₁` to `T₁` over `q₁`. -/
theorem of_injective {E₁ G₁ E₁' Q₁ : Type*} [Group E₁] [Group G₁] [Group E₁'] [Group Q₁]
    {S₁ : GroupExtension M E₁ G₁} {T₁ : GroupExtension A E₁' Q₁} {q₁ : G₁ →* Q₁} [Finite q₁.ker]
    {φ₁ : E₁ →* E₁'} (h : S.IsTransferHom T q i φ)
    {p : G₁ →* G} {p' : Q₁ →* Q} {ρ : E₁ →* E} {ρ' : E₁' →* E'}
    (hp : Function.Injective p) (hp' : Function.Injective p') (hker : q.ker ≤ p.range)
    (hq : p'.comp q₁ = q.comp p) (hinl : ρ.comp S₁.inl = S.inl)
    (hright : S.rightHom.comp ρ = p.comp S₁.rightHom) (hinl' : ρ'.comp T₁.inl = T.inl)
    (hright' : T.rightHom.comp ρ' = p'.comp T₁.rightHom) (hφ : ρ'.comp φ₁ = φ.comp ρ) :
    S₁.IsTransferHom T₁ q₁ i φ₁ := by
  have hmem (g : G₁) : p g ∈ q.ker ↔ g ∈ q₁.ker := by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← MonoidHom.comp_apply, ← hq, MonoidHom.comp_apply,
      map_eq_one_iff p' hp']
  have hright_apply (e : E₁) : S.rightHom (ρ e) = p (S₁.rightHom e) := DFunLike.congr_fun hright e
  refine ⟨MonoidHom.ext fun e ↦ hp' ?_, fun x a ha ↦ ?_⟩
  · calc p' (T₁.rightHom (φ₁ e)) = T.rightHom (φ (ρ e)) := by
          rw [← MonoidHom.comp_apply φ, ← hφ, ← MonoidHom.comp_apply p', ← hright',
            MonoidHom.comp_apply, MonoidHom.comp_apply]
      _ = p' (q₁ (S₁.rightHom e)) := by
          rw [h.rightHom_apply, hright_apply, ← MonoidHom.comp_apply p', hq, MonoidHom.comp_apply]
  · -- the restriction of `ρ` to the inverse images of the two kernels
    let ρ₀ : q₁.ker.comap S₁.rightHom →* q.ker.comap S.rightHom :=
      ρ.restrict fun e he ↦ Subgroup.mem_comap.2 <| by
        rw [hright_apply]
        exact (hmem _).2 he
    let p₀ : q₁.ker →* q.ker := p.restrict fun g hg ↦ (hmem g).2 hg
    have hp₀ : Function.Bijective p₀ := by
      refine ⟨fun g g' hg ↦ Subtype.ext (hp (congrArg Subtype.val hg)), fun g ↦ ?_⟩
      obtain ⟨g', hg'⟩ := hker g.property
      exact ⟨⟨g', (hmem g').1 (hg' ▸ g.property)⟩, Subtype.ext hg'⟩
    refine (h.map_eq_transfer (ρ₀ x) a ?_).trans
      (transfer_apply_of_bijective hp₀ (MonoidHom.ext fun m ↦ Subtype.ext ?_)
        (MonoidHom.ext fun e ↦ Subtype.ext ?_) x)
    · refine (DFunLike.congr_fun hφ (x : E₁)).symm.trans ?_
      rw [MonoidHom.comp_apply, ha, ← MonoidHom.comp_apply, hinl']
    · exact (congrArg ρ (restrict_inl S₁ _ m)).trans
        ((DFunLike.congr_fun hinl m).trans (restrict_inl S _ m).symm)
    · exact (restrict_rightHom S _ _).trans
        ((hright_apply e).trans (congrArg p (restrict_rightHom S₁ _ e).symm))

end IsTransferHom

end Basic

section Exists

variable {M G A Q : Type} {E E' : Type*} [CommGroup M] [Group E] [Group G] [CommGroup A] [Group E']
  [Group Q] [MulDistribMulAction G M] [MulDistribMulAction Q A] {S : GroupExtension M E G}
  {T : GroupExtension A E' Q} (q : G →* Q) [Finite q.ker] (i : A →* M)

/-- The class of the pushout of `1 → N → E → Q → 1` along the transfer `N → A`, where `N` is the
inverse image of `ker q`, inflates to the class of `S` multiplied by the order of `ker q`. -/
private theorem map_cohomologyClass_mapFactorSet
    {S' : GroupExtension (q.ker.comap S.rightHom) E Q}
    (hS'l : S'.inl = (q.ker.comap S.rightHom).subtype) (hS'r : S'.rightHom = q.comp S.rightHom)
    (hi : ∀ (g : G) (a : A), i (q g • a) = g • i a) (hS : S.InducesAction) (σ : S.Section)
    (hσ : σ 1 = 1) (f : q.ker.comap S.rightHom →* A)
    (hf : ∀ e n, f (S'.conjAct e n) = S'.rightHom e • f n)
    (hif : ∀ x, i (f x) = (S.restrict q.ker).transfer x) (s : S'.Section) (hs : s 1 = 1) :
    groupCohomology.map q (Rep.mapOfMulDistribMulAction q i hi) 2
        (s.mapFactorSet hs f hf).cohomologyClass =
      Nat.card q.ker • (factorSet σ hσ hS).cohomologyClass := by
  have := Fintype.ofFinite q.ker
  set β := s.mapFactorSet hs f hf
  rw [← cohomologyClass_factorSet_groupExtension β β.canonicalSection β.canonicalSection_one]
  -- the homomorphism `E →* β.Extension` over `q` is `f` on the kernel of `E → Q`, hence the norm
  -- on `M`
  refine map_cohomologyClass_factorSet_eq_natCard_nsmul q (f.comp (S.restrict q.ker).inl) i hi
    (fun m ↦ (hif _).trans ((hS.restrict q.ker).transfer_inl m)) (s.toMapFactorSetHom hs f hf)
    (MonoidHom.ext fun m ↦ ?_) (MonoidHom.ext fun e ↦ by simp [β, hS'r]) hS
    β.inducesAction_groupExtension σ hσ _ _
  have := s.toMapFactorSetHom_inl hs f hf ((S.restrict q.ker).inl m)
  rw [hS'l, Subgroup.subtype_apply, restrict_inl] at this
  simpa [β] using this

variable {q i}

/-- **Existence of transfer homomorphisms.** Let `q : G →* Q` be surjective with finite kernel, and
let `i` be injective, equivariant along `q`, and onto the elements of `M` fixed by `ker q`. Suppose
that inflation `H²(Q, A) → H²(G, M)` is injective, and that it sends the class of `T` to the class
of `S` multiplied by the order of `ker q`. Then there is a transfer homomorphism from `S` to `T`. -/
theorem exists_isTransferHom (hS : S.InducesAction) (hT : T.InducesAction)
    (hq : Function.Surjective q) (hinj : Function.Injective i)
    (hi : ∀ (g : G) (a : A), i (q g • a) = g • i a)
    (hfix : ∀ m : M, (∀ g ∈ q.ker, g • m = m) → m ∈ i.range)
    (hinf : Function.Injective (groupCohomology.map q (Rep.mapOfMulDistribMulAction q i hi) 2))
    (σ : S.Section) (hσ : σ 1 = 1) (τ : T.Section) (hτ : τ 1 = 1)
    (hclass : groupCohomology.map q (Rep.mapOfMulDistribMulAction q i hi) 2
      (factorSet τ hτ hT).cohomologyClass = Nat.card q.ker • (factorSet σ hσ hS).cohomologyClass) :
    ∃ φ : E →* E', S.IsTransferHom T q i φ := by
  have hsurj : Function.Surjective (q.comp S.rightHom) := hq.comp S.rightHom_surjective
  let S' : GroupExtension (q.ker.comap S.rightHom) E Q :=
    ofMulEquivKer hsurj (MulEquiv.subgroupCongr (MonoidHom.comap_ker q S.rightHom))
  have hS'l : S'.inl = (q.ker.comap S.rightHom).subtype := by
    rw [ofMulEquivKer_inl]
    exact MonoidHom.ext fun x ↦ MulEquiv.subgroupCongr_apply (MonoidHom.comap_ker q S.rightHom) x
  have hS'r : S'.rightHom = q.comp S.rightHom := ofMulEquivKer_rightHom hsurj _
  -- the transfer has values fixed by `ker q`, so it factors through `A`
  let f : q.ker.comap S.rightHom →* A := (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp
    ((S.restrict q.ker).transfer.codRestrict i.range fun x ↦ hfix _ fun g hg ↦
      (hS.restrict q.ker).smul_transfer ⟨g, hg⟩ x)
  have hif (x) : i (f x) = (S.restrict q.ker).transfer x := by
    simp [f, MonoidHom.apply_ofInjective_symm]
  have hf (e n) : f (S'.conjAct e n) = S'.rightHom e • f n := hinj <| by
    rw [hif, hS'r, MonoidHom.comp_apply, hi, hif, ← hS.transfer_restrict_conjNormal]
    congr 1
    refine S'.inl_injective (S'.inl_conjAct_comm.trans ?_)
    simp [hS'l, MulAut.conjNormal_apply]
  obtain ⟨s, hs⟩ : ∃ s : S'.Section, s 1 = 1 :=
    ⟨normalizeSection S'.surjInvRightHom, normalizeSection_one _⟩
  let Φ := s.toMapFactorSetHom hs f hf
  obtain ⟨ε⟩ := (nonempty_equiv_groupExtension_iff (s.mapFactorSet hs f hf) τ hτ hT).2 <| hinf <| by
    rw [hclass, map_cohomologyClass_mapFactorSet q i hS'l hS'r hi hS σ hσ f hf hif s hs]
  refine ⟨ε.symm.toMulEquiv.toMonoidHom.comp Φ, ?_, fun x a ha ↦ ?_⟩
  · ext e
    simp [Φ, FactorSet.groupExtension_rightHom, hS'r]
  · have hx : Φ x = FactorSet.inl _ (f x) := by
      simpa [hS'l] using s.toMapFactorSetHom_inl hs f hf x
    have : ε.symm (Φ x) = T.inl (f x) := by
      rw [hx, ← FactorSet.groupExtension_inl, GroupExtension.Equiv.map_inl]
    rw [← hif, T.inl_injective (ha.symm.trans this)]

end Exists

end GroupExtension
