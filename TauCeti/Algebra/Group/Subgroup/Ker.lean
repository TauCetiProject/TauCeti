/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Order
import Mathlib.GroupTheory.Coset.Basic

/-!
# Ranges and equality loci of group homomorphisms

This file supplies the characteristic membership equation for the subgroup equality locus, the
invariance of the range of a group homomorphism under precomposition with a surjection, the
commutativity of the range as pairwise commutation of values, the compatibility of ranges and
kernels with a commutative square, the range and kernel of the pointwise inverse of a homomorphism
into a commutative group, the invariance of the kernel under postcomposition with an injective
monoid homomorphism, the kernel of a pointwise product of homomorphisms, the kernel of a
homomorphism into a product, the kernel of a homomorphism into `Multiplicative A` as an additive
homomorphism, componentwise kernel subgroups `MonoidHom.kerOn` (with their lattice laws and
invariance under compatible endomorphisms `MonoidHom.map_mem_kerOn_compl`), and the homomorphism
between the ranges of two homomorphisms out of the same group when the first kernel lies in the
second, an isomorphism when the kernels are equal (from the codomain of the first when it is
surjective).
For a commutative source group, if the integer power map is bijective on the kernel, an element
with image `x ^ n` has a unique `n`-th root with image `x` whenever `x` has a preimage.

The kernel of an equivariant group homomorphism has twisted conjugation endomorphisms.

## Main results

* `MonoidHom.mul_inv_section_mem_ker`, `AddMonoidHom.add_neg_section_mem_ker`: division by the lift
  of the image lies in the kernel.
* `MonoidHom.mem_eqLocus`: membership in the equality locus is pointwise equality.
* `MonoidHom.range_comp_of_surjective`: precomposition with a surjection preserves the range.
* `MonoidHom.range_le_comap_range_of_comp_eq`: in a commutative square, the range of one side is
  carried into the range of the opposite side.
* `MonoidHom.range_eq_comap_range_of_comp_eq`: if moreover the map between the targets is injective
  and the map between the sources is surjective, the range of one side is the preimage of the range
  of the opposite side.
* `MonoidHom.ker_le_comap_ker_of_comp_eq`: in a commutative square, the kernel of one side is
  carried into the kernel of the opposite side.
* `MonoidHom.existsUnique_map_eq_and_zpow_eq_of_bijective_ker_zpow`: for a commutative source group,
  bijectivity of powers on the kernel gives unique roots in the prescribed fibre.
* `MonoidHom.forall_commute_iff_isMulCommutative_range`: the values of a homomorphism commute
  pairwise exactly when its range is commutative.
* `MonoidHom.range_inv`, `MonoidHom.ker_inv`: the pointwise inverse `f⁻¹` has the same range and
  kernel as `f`.
* `MonoidHom.ker_comp_of_injective_of_monoid`: postcomposing with an injective homomorphism of
  monoids does not change the kernel.
* `MonoidHom.ker_compl₂_compr₂_of_injective`, `AddMonoidHom.ker_compl₂_compr₂_of_injective`:
  postcomposing a bimultiplicative or biadditive pairing with an injective homomorphism on its
  target preserves the kernel of precomposition in the second slot.
* `MonoidHom.mem_ker_compl₂_subtype_iff`, `AddMonoidHom.mem_ker_compl₂_subtype_iff`:
  membership in the kernel of a pairing restricted on its second slot to a subgroup is pointwise
  triviality against that subgroup.
* `MonoidHom.mem_ker_zpowGroupHom`, `AddMonoidHom.mem_ker_zsmulAddGroupHom`: membership in the
  kernel of an integer power map or of the multiplication by an integer.
* `MonoidHom.mem_ker_evalMonoidHom`, `AddMonoidHom.mem_ker_evalAddMonoidHom`: membership in the
  kernel of evaluation at a coordinate.
* `Units.mem_ker_map`: a unit lies in the kernel of `Units.map f` exactly when `f` sends it
  to one.
* `MonoidHom.ker_inf_ker_le_ker_mul`: the kernel of `f * g` contains the kernels' intersection.
* `MonoidHom.ker_pi`: the kernel of `MonoidHom.pi f` is the intersection of the kernels of the
  `f i`.
* `MonoidHom.ker_toAdditiveLeft`: the kernel of `f : G →* Multiplicative A` viewed as an additive
  homomorphism is its kernel viewed as an additive subgroup.
* `MonoidHom.kerOn`, `MonoidHom.mem_kerOn`, `MonoidHom.kerOn_anti`, `MonoidHom.kerOn_empty`,
  `MonoidHom.kerOn_union`, `MonoidHom.kerOn_iUnion`: componentwise kernel subgroup
  `⨅ i ∈ S, (p i).ker` and its lattice laws.
* `MonoidHom.map_mem_kerOn_compl`: an endomorphism `τ` compatible with `p` along `π` preserves
  `kerOn p Sᶜ` for any `π`-backward-invariant set `S`.
* `MonoidHom.rangeHom`: for `f : C →* N` and `g : C →* N'` with `f.ker ≤ g.ker`, the
  homomorphism `f.range →* g.range` sending `f c` to `g c`.
* `MonoidHom.rangeEquivRange`: for `f.ker = g.ker`, the isomorphism `f.range ≃* g.range` sending
  `f c` to `g c`.
* `MonoidHom.equivRangeOfSurjective`: for surjective `f : C →* N` with `f.ker = g.ker`, the
  isomorphism `N ≃* g.range` sending `f c` to `g c`.
* `MonoidHom.extend_subtype_comp_mul_of_mem_map_ker`: extending `f ∘ red` from a subgroup `H ≤ G`
  by zero is right-invariant under `red.ker.map H.subtype`.
* `MonoidHom.preimage_image_eq_mul_ker`, `AddMonoidHom.preimage_image_eq_add_ker`: the preimage of
  the image of a set is its product with the kernel.
* `MonoidHom.finite_ker_codRestrict_domRestrict`, `AddMonoidHom.finite_ker_codRestrict_domRestrict`:
  a homomorphism with finite kernel still has finite kernel when its source and target are
  restricted.
* `Subgroup.sup_hom_ext`: homomorphisms out of a join are determined by their restrictions.
-/

public section

open scoped Pointwise

namespace MonoidHom

variable {Γ H H' : Type*} [Monoid Γ] [Group H] [MulOneClass H']
  {α : Γ →* MulAut H} {α' : Γ →* MulAut H'} (f : H →* H')

/-- The endomorphism `x ↦ h * α γ x * h⁻¹` of the kernel of an equivariant homomorphism. -/
def kerConj (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (γ : Γ) (h : H) : f.ker →* f.ker :=
  ((MulAut.conj h * α γ).toMonoidHom.domRestrict f.ker).codRestrict f.ker fun x ↦ by
    have hx : α γ x.val ∈ f.ker := by
      rw [MonoidHom.mem_ker, hf, MonoidHom.mem_ker.mp x.property, map_one]
    exact f.normal_ker.conj_mem _ hx h

/-- The ambient value of the twisted kernel endomorphism. -/
@[simp]
theorem coe_kerConj_apply (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (γ : Γ) (h : H)
    (x : f.ker) : (MonoidHom.kerConj f hf γ h x : H) = h * α γ x * h⁻¹ := by
  simp [kerConj]

end MonoidHom

namespace MonoidHom

/-- Division of an element by the lift of its image gives an element of the kernel. The section `s`
is not assumed to be a homomorphism. -/
@[to_additive /-- Subtracting from an element the lift of its image gives an element of the kernel.
The section `s` is not assumed to be a homomorphism. -/]
theorem mul_inv_section_mem_ker {G H : Type*} [Group G] [MulOneClass H] (f : G →* H) {s : H → G}
    (hs : Function.RightInverse s f) (g : G) : g * (s (f g))⁻¹ ∈ f.ker := by
  rw [← div_eq_mul_inv, f.div_mem_ker_iff]
  exact (hs (f g)).symm

variable {G M : Type*} [Group G] [Monoid M]

/-- Membership in the equality locus of two monoid homomorphisms out of a group is pointwise
equality. -/
@[to_additive (attr := simp)]
theorem mem_eqLocus {f g : G →* M} {x : G} : x ∈ f.eqLocus g ↔ f x = g x :=
  Iff.rfl

/-- Precomposition with a surjective group homomorphism does not change the range. -/
@[to_additive /-- Precomposition with a surjective additive group homomorphism does not change the
range. -/]
theorem range_comp_of_surjective {N P : Type*} [Group N] [Group P] (g : N →* P) (f : G →* N)
    (hf : Function.Surjective f) : (g.comp f).range = g.range :=
  SetLike.coe_injective <| by simpa only [coe_range, coe_comp] using hf.range_comp g

/-- In a commutative square `f₁ ∘ d = d' ∘ f₀` of group homomorphisms, `f₁` carries the range of
`d` into the range of `d'`; this is what makes the square induce a map of cokernels
`H ⧸ range d → H' ⧸ range d'` when the ranges are normal. -/
@[to_additive /-- In a commutative square `f₁ ∘ d = d' ∘ f₀` of additive group homomorphisms, `f₁`
carries the range of `d` into the range of `d'`; this is what makes the square induce a map
`H ⧸ range d → H' ⧸ range d'` of cokernels. -/]
theorem range_le_comap_range_of_comp_eq {H G' H' : Type*} [Group H] [Group G'] [Group H']
    {d : G →* H} {d' : G' →* H'} {f₀ : G →* G'} {f₁ : H →* H'} (h : f₁.comp d = d'.comp f₀) :
    d.range ≤ d'.range.comap f₁ := by
  rintro _ ⟨a, rfl⟩
  exact ⟨f₀ a, (DFunLike.congr_fun h a).symm⟩

/-- In a commutative square `f₁ ∘ d = d' ∘ f₀` of group homomorphisms with `f₁` injective and `f₀`
surjective, the range of `d` is the preimage under `f₁` of the range of `d'`. -/
@[to_additive /-- In a commutative square `f₁ ∘ d = d' ∘ f₀` of additive group homomorphisms with
`f₁` injective and `f₀` surjective, the range of `d` is the preimage under `f₁` of the range of
`d'`. -/]
theorem range_eq_comap_range_of_comp_eq {H G' H' : Type*} [Group H] [Group G'] [Group H']
    {d : G →* H} {d' : G' →* H'} {f₀ : G →* G'} {f₁ : H →* H'} (h : f₁.comp d = d'.comp f₀)
    (h₁ : Function.Injective f₁) (h₀ : Function.Surjective f₀) :
    d.range = d'.range.comap f₁ := by
  rw [← range_comp_of_surjective d' f₀ h₀, ← h, range_comp,
    Subgroup.comap_map_eq_self_of_injective h₁]

/-- In a commutative square `f₁ ∘ d = d' ∘ f₀` of monoid homomorphisms out of the groups `G` and
`G'`, `f₀` carries the kernel of `d` into the kernel of `d'`; this is what makes the square restrict
to a map of kernels `ker d → ker d'`. -/
@[to_additive /-- In a commutative square `f₁ ∘ d = d' ∘ f₀` of additive monoid homomorphisms out of
the additive groups `G` and `G'`, `f₀` carries the kernel of `d` into the kernel of `d'`; this is
what makes the square restrict to a map `ker d → ker d'` of kernels. -/]
theorem ker_le_comap_ker_of_comp_eq {H G' H' : Type*} [MulOneClass H] [Group G'] [MulOneClass H']
    {d : G →* H} {d' : G' →* H'} {f₀ : G →* G'} {f₁ : H →* H'} (h : f₁.comp d = d'.comp f₀) :
    d.ker ≤ d'.ker.comap f₀ := fun a ha => by
  rw [Subgroup.mem_comap, mem_ker, ← comp_apply, ← h, comp_apply, mem_ker.mp ha, map_one]

/-- For a commutative source group, if taking the `n`-th power is bijective on the kernel,
an element over `x ^ n` has a unique `n`-th root over `x` whenever `x` has a preimage. -/
@[to_additive
  /-- For an additive commutative source group, if multiplication by `n` is bijective on the
  kernel, an element over `n • x` has a unique solution over `x` whenever `x` has a preimage. -/]
theorem existsUnique_map_eq_and_zpow_eq_of_bijective_ker_zpow {A B : Type*} [CommGroup A] [Group B]
    (f : A →* B) {n : ℤ} (hn : Function.Bijective (fun x : f.ker ↦ x ^ n))
    {x : B} {b y : A} (hb : f b = x) (hy : f y = x ^ n) :
    ∃! z : A, f z = x ∧ z ^ n = y := by
  subst x
  let e := f.fiberEquivKer b
  let y' : f ⁻¹' {f (b ^ n)} := ⟨y, by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, map_zpow] using hy⟩
  let k := f.fiberEquivKer (b ^ n) y'
  let eSub := Equiv.subtypeSubtypeEquivSubtypeInter (fun z ↦ f z = f b) (fun z ↦ z ^ n = y)
  apply eSub.existsUnique_subtype_congr.mp
  refine (e.existsUnique_congr (p := fun z ↦ z.val ^ n = y) (q := fun z ↦ z ^ n = k) ?_).mpr
    (hn.existsUnique k)
  intro z
  rw [← SetLike.coe_eq_coe]
  simp only [e, k, y', fiberEquivKer_apply, Subgroup.coe_zpow, mul_zpow, inv_zpow, mul_right_inj]

/-- The values of a group homomorphism commute pairwise exactly when its range is commutative. -/
@[to_additive /-- The values of an additive group homomorphism commute pairwise exactly when its
range is commutative. -/]
theorem forall_commute_iff_isMulCommutative_range {H : Type*} [Group H] (f : G →* H) :
    (∀ a b : G, Commute (f a) (f b)) ↔ IsMulCommutative f.range := by
  rw [isMulCommutative_iff_of_setLike]
  constructor
  · rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact h a b
  · intro h a b
    exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

/-- The pointwise inverse of a homomorphism into a commutative group has the same range. -/
@[to_additive (attr := simp) /-- The pointwise negation of a homomorphism into a commutative
additive group has the same range. -/]
theorem range_inv {H : Type*} [CommGroup H] (f : G →* H) : f⁻¹.range = f.range := by
  ext
  simp only [mem_range]
  exact inv_surjective.exists.trans (by simp)

/-- The pointwise inverse of a homomorphism into a commutative group has the same kernel. -/
@[to_additive (attr := simp) /-- The pointwise negation of a homomorphism into a commutative
additive group has the same kernel. -/]
theorem ker_inv {H : Type*} [CommGroup H] (f : G →* H) : f⁻¹.ker = f.ker := by
  ext x
  simp

/-- Postcomposing a homomorphism out of a group with an injective homomorphism of monoids does not
change the kernel. Unlike `MonoidHom.ker_comp_of_injective`, the middle monoid need not be a
group. -/
@[to_additive /-- Postcomposing a homomorphism out of an additive group with an injective
homomorphism of additive monoids does not change the kernel. Unlike
`AddMonoidHom.ker_comp_of_injective`, the middle additive monoid need not be an additive group. -/]
theorem ker_comp_of_injective_of_monoid {N : Type*} [MulOneClass N] (f : G →* M) (g : M →* N)
    (hg : Function.Injective g) : (g.comp f).ker = f.ker := by
  ext x
  simp [hg.eq_iff' (map_one g)]

/-- Postcomposing a bimultiplicative pairing with an injective monoid homomorphism on its target
preserves the kernel of precomposition in the second slot. -/
@[to_additive /-- Postcomposing a biadditive pairing with an injective additive homomorphism on
its target preserves the kernel of precomposition in the second slot. -/]
theorem ker_compl₂_compr₂_of_injective {A B C D Q : Type*} [Group A] [MulOneClass B]
    [CommMonoid C] [CommMonoid D] [MulOneClass Q]
    (f : A →* B →* C) (g : Q →* B) (i : C →* D) (hi : Function.Injective i) :
    ((f.compr₂ i).compl₂ g).ker = (f.compl₂ g).ker := by
  ext a
  simp only [mem_ker, DFunLike.ext_iff, compl₂_apply, compr₂_apply, one_apply]
  exact forall_congr' fun q ↦ map_eq_one_iff i hi

/-- Membership in the kernel of a bimultiplicative pairing restricted on the second slot to a
subgroup `H` is pointwise triviality against `H`. -/
@[to_additive (attr := simp high) /-- Membership in the kernel of a biadditive pairing
restricted on the second slot to an additive subgroup `H` is pointwise triviality against `H`. -/]
theorem mem_ker_compl₂_subtype_iff {A B C : Type*} [Group A] [Group B] [CommMonoid C]
    (f : A →* B →* C) (H : Subgroup B) {a : A} :
    a ∈ (f.compl₂ H.subtype).ker ↔ ∀ b ∈ H, f a b = 1 := by
  simp only [mem_ker, DFunLike.ext_iff, compl₂_apply, one_apply, Subtype.forall,
    Subgroup.subtype_apply]

/-- An element in the kernels of both `f` and `g` is in the kernel of their pointwise product. -/
@[to_additive /-- An element in the kernels of both `f` and `g` is in the kernel of their
pointwise sum. -/]
theorem ker_inf_ker_le_ker_mul {H : Type*} [CommMonoid H] (f g : G →* H) :
    f.ker ⊓ g.ker ≤ (f * g).ker :=
  fun x hx ↦ by simp [mem_ker.mp hx.1, mem_ker.mp hx.2]

/-- The kernel of a homomorphism into a product is the intersection of the kernels of its
components. This is the family version of `MonoidHom.ker_prod`. -/
@[to_additive /-- The kernel of an additive homomorphism into a product is the intersection of the
kernels of its components. This is the family version of `AddMonoidHom.ker_prod`. -/]
theorem ker_pi {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)] (f : ∀ i, G →* H i) :
    (MonoidHom.pi f).ker = ⨅ i, (f i).ker := by
  ext x
  simp [mem_ker, Subgroup.mem_iInf, funext_iff]

/-- The kernel of `f : G →* Multiplicative A`, viewed as an additive homomorphism
`Additive G →+ A`, is the kernel of `f` viewed as an additive subgroup. This is the
`toAdditiveLeft` version of `MonoidHom.coe_toAdditive_ker`. -/
@[simp]
theorem ker_toAdditiveLeft {A : Type*} [AddZeroClass A] (f : G →* Multiplicative A) :
    (MonoidHom.toAdditiveLeft f).ker = Subgroup.toAddSubgroup f.ker :=
  rfl

/-- The subgroup of elements annihilated by every component homomorphism `p i` for `i ∈ S`. -/
def kerOn {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    (p : ∀ i : ι, G →* H i) (S : Set ι) : Subgroup G :=
  ⨅ i ∈ S, (p i).ker

/-- `kerOn p S` is the infimum of `(p i).ker` over `i ∈ S`. -/
theorem kerOn_eq_iInf {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    (p : ∀ i : ι, G →* H i) (S : Set ι) : kerOn p S = ⨅ i ∈ S, (p i).ker :=
  (rfl)

/-- Every `kerOn p S` is a normal subgroup of `G`. -/
instance kerOn_normal {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    (p : ∀ i : ι, G →* H i) (S : Set ι) : (kerOn p S).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_iInf_normal fun _ ↦ inferInstance

/-- An element lies in `kerOn p S` iff its `i`-th component is `1` for all `i ∈ S`. -/
@[simp]
theorem mem_kerOn {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    {p : ∀ i : ι, G →* H i} {S : Set ι} {g : G} : g ∈ kerOn p S ↔ ∀ i ∈ S, p i g = 1 := by
  simp [kerOn, Subgroup.mem_iInf, mem_ker]

/-- `kerOn` is antitone in the set of components. -/
theorem kerOn_anti {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    (p : ∀ i : ι, G →* H i) : Antitone (kerOn p) :=
  fun _ _ hST ↦ iInf_le_iInf_of_subset hST

/-- `kerOn` on the empty set is the whole group. -/
@[simp]
theorem kerOn_empty {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    (p : ∀ i : ι, G →* H i) : kerOn p ∅ = ⊤ := by
  simp [kerOn]

/-- `kerOn` turns binary unions into subgroup intersections. -/
theorem kerOn_union {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    (p : ∀ i : ι, G →* H i) (S T : Set ι) : kerOn p (S ∪ T) = kerOn p S ⊓ kerOn p T :=
  iInf_union

/-- `kerOn` turns indexed unions into subgroup infima. -/
theorem kerOn_iUnion {ι α : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    (p : ∀ i : ι, G →* H i) (U : α → Set ι) : kerOn p (⋃ a, U a) = ⨅ a, kerOn p (U a) :=
  iInf_iUnion U (fun i ↦ (p i).ker)

/-- If `(p (π i)).ker ≤ (p i).ker.comap τ` and `S` is `π`-backward-invariant (`π ⁻¹' S ⊆ S`), then
`τ` maps `kerOn p Sᶜ` into itself. -/
theorem map_mem_kerOn_compl {ι : Type*} {H : ι → Type*} [∀ i, MulOneClass (H i)]
    {p : ∀ i : ι, G →* H i} {τ : G →* G} {π : ι → ι}
    (hp : ∀ i, (p (π i)).ker ≤ (p i).ker.comap τ) {S : Set ι} (hS : π ⁻¹' S ⊆ S) {t : G}
    (ht : t ∈ kerOn p Sᶜ) : τ t ∈ kerOn p Sᶜ :=
  mem_kerOn.mpr fun i hi ↦ hp i (mem_kerOn.mp ht (π i) (fun h ↦ hi (hS h)))

section rangeEquivRange

variable {C N N' : Type*} [Group C] [Group N] [Group N'] (f : C →* N) (g : C →* N')

/-- Two injective homomorphisms out of the same group have the same kernel, the trivial one. -/
@[to_additive /-- Two injective additive homomorphisms out of the same additive group have the
same kernel, the trivial one. -/]
theorem ker_eq_ker_of_injective {f : C →* N} {g : C →* N'} (hf : Function.Injective f)
    (hg : Function.Injective g) : f.ker = g.ker := by
  rw [(ker_eq_bot_iff f).2 hf, (ker_eq_bot_iff g).2 hg]

/-- For `f.ker ≤ g.ker`, the homomorphism `f.range →* g.range` sending `f c` to `g c`. -/
@[to_additive /-- For `f.ker ≤ g.ker`, the additive homomorphism `f.range →+ g.range` sending
`f c` to `g c`. -/]
noncomputable def rangeHom (h : f.ker ≤ g.ker) : f.range →* g.range :=
  f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨g.rangeRestrict, by rwa [ker_rangeRestrict, ker_rangeRestrict]⟩

variable {f g}

@[to_additive (attr := simp)]
theorem rangeHom_rangeRestrict (h : f.ker ≤ g.ker) (c : C) :
    rangeHom f g h (f.rangeRestrict c) = g.rangeRestrict c :=
  liftOfRightInverse_comp_apply ..

@[to_additive (attr := simp)]
theorem rangeHom_comp_rangeRestrict (h : f.ker ≤ g.ker) :
    (rangeHom f g h).comp f.rangeRestrict = g.rangeRestrict :=
  ext (rangeHom_rangeRestrict h)

variable (f g)

/-- For homomorphisms `f : C →* N` and `g : C →* N'` with the same kernel, the isomorphism
`f.range ≃* g.range` sending `f c` to `g c`, with inverse sending `g c` to `f c`. -/
@[to_additive /-- For additive homomorphisms `f : C →+ N` and `g : C →+ N'` with the same kernel,
the isomorphism `f.range ≃+ g.range` sending `f c` to `g c`, with inverse sending `g c` to
`f c`. -/]
noncomputable def rangeEquivRange (h : f.ker = g.ker) : f.range ≃* g.range :=
  (rangeHom f g h.le).toMulEquiv (rangeHom g f h.ge)
    ((cancel_right f.rangeRestrict_surjective).1 <| by
      rw [comp_assoc, rangeHom_comp_rangeRestrict, rangeHom_comp_rangeRestrict, id_comp])
    ((cancel_right g.rangeRestrict_surjective).1 <| by
      rw [comp_assoc, rangeHom_comp_rangeRestrict, rangeHom_comp_rangeRestrict, id_comp])

variable {f g}

/-- As a homomorphism, `rangeEquivRange f g h` is `rangeHom f g h.le`. -/
@[to_additive (attr := simp) /-- As an additive homomorphism, `rangeEquivRange f g h` is
`rangeHom f g h.le`. -/]
theorem rangeEquivRange_toMonoidHom (h : f.ker = g.ker) :
    (rangeEquivRange f g h : f.range →* g.range) = rangeHom f g h.le :=
  (rfl)

@[to_additive (attr := simp)]
theorem rangeEquivRange_rangeRestrict (h : f.ker = g.ker) (c : C) :
    rangeEquivRange f g h (f.rangeRestrict c) = g.rangeRestrict c :=
  rangeHom_rangeRestrict h.le c

-- Not `@[simp]`: `simp` proves it by `rangeEquivRange_toMonoidHom` and
-- `rangeHom_comp_rangeRestrict`.
@[to_additive]
theorem rangeEquivRange_comp_rangeRestrict (h : f.ker = g.ker) :
    (MonoidHom.ofClass (rangeEquivRange f g h)).comp f.rangeRestrict = g.rangeRestrict :=
  rangeHom_comp_rangeRestrict h.le

@[to_additive (attr := simp)]
theorem rangeEquivRange_symm_rangeRestrict (h : f.ker = g.ker) (c : C) :
    (rangeEquivRange f g h).symm (g.rangeRestrict c) = f.rangeRestrict c :=
  rangeHom_rangeRestrict h.ge c

/-- For a surjective homomorphism `f : C →* N` and a homomorphism `g : C →* N'` with the same
kernel, the isomorphism `N ≃* g.range` sending `f c` to `g c`. -/
@[to_additive /-- For a surjective additive homomorphism `f : C →+ N` and an additive homomorphism
`g : C →+ N'` with the same kernel, the isomorphism `N ≃+ g.range` sending `f c` to `g c`. -/]
noncomputable def equivRangeOfSurjective (hf : Function.Surjective f) (h : f.ker = g.ker) :
    N ≃* g.range :=
  (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr (range_eq_top.2 hf).symm)).trans
    (rangeEquivRange f g h)

@[to_additive (attr := simp)]
theorem equivRangeOfSurjective_apply (hf : Function.Surjective f) (h : f.ker = g.ker) (c : C) :
    equivRangeOfSurjective hf h (f c) = g.rangeRestrict c := by
  rw [← rangeEquivRange_rangeRestrict h, equivRangeOfSurjective, MulEquiv.trans_apply]
  apply congrArg
  ext
  simp

@[to_additive (attr := simp)]
theorem equivRangeOfSurjective_symm_rangeRestrict (hf : Function.Surjective f)
    (h : f.ker = g.ker) (c : C) : (equivRangeOfSurjective hf h).symm (g.rangeRestrict c) = f c := by
  rw [MulEquiv.symm_apply_eq, equivRangeOfSurjective_apply]

end rangeEquivRange

/-- Extending `f ∘ red` from a subgroup `H ≤ G` by zero is right-invariant under
`red.ker.map H.subtype`. -/
theorem extend_subtype_comp_mul_of_mem_map_ker {Q A : Type*} [Group Q] [Zero A]
    {H : Subgroup G} (red : H →* Q) (f : Q → A) (g k : G)
    (hk : k ∈ red.ker.map H.subtype) :
    Function.extend H.subtype (f ∘ red) 0 (g * k) =
      Function.extend H.subtype (f ∘ red) 0 g := by
  rcases hk with ⟨k, hk, rfl⟩
  by_cases hg : g ∈ H
  · lift g to H using hg
    rw [H.subtype_apply, ← H.coe_mul]
    simp only [Subgroup.coe_subtype, Subtype.val_injective.extend_apply, Function.comp_apply,
      map_mul, MonoidHom.mem_ker.mp hk, mul_one]
  · simp [H.mul_mem_cancel_right k.property, hg]

end MonoidHom

namespace Subgroup

/-- A homomorphism out of a join of subgroups is determined by its restrictions to both
factors, without any normalization hypothesis. -/
theorem sup_hom_ext {G M : Type*} [Group G] [Monoid M] (H K : Subgroup G)
    {F F' : ↥(H ⊔ K) →* M}
    (hH : ∀ a : H, F (inclusion le_sup_left a) = F' (inclusion le_sup_left a))
    (hK : ∀ b : K, F (inclusion le_sup_right b) = F' (inclusion le_sup_right b)) : F = F' := by
  have hsup : H ⊔ K ≤ (F.eqLocus F').map (H ⊔ K).subtype := by
    apply sup_le
    · intro a ha
      exact ⟨inclusion le_sup_left (⟨a, ha⟩ : H), hH ⟨a, ha⟩, by simp⟩
    · intro b hb
      exact ⟨inclusion le_sup_right (⟨b, hb⟩ : K), hK ⟨b, hb⟩, by simp⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy, heq⟩ := hsup x.property
  have hxy : y = x := Subtype.ext heq
  exact hxy ▸ hy

end Subgroup

/-- An element is in the kernel of the power map with exponent `k` exactly when its `k`-th power is
one. -/
@[to_additive /-- An element is in the kernel of the multiplication by the integer `k` exactly when
its `k`-th multiple is zero. -/]
theorem MonoidHom.mem_ker_zpowGroupHom {M : Type*} [CommGroup M] {k : ℤ} {x : M} :
    x ∈ (zpowGroupHom (α := M) k).ker ↔ x ^ k = 1 := by
  rw [MonoidHom.mem_ker, zpowGroupHom_apply]

/-- A family lies in the kernel of evaluation at `i` exactly when its `i`-th coordinate is one. -/
@[to_additive /-- A family lies in the kernel of evaluation at `i` exactly when its `i`-th
coordinate is zero. -/]
theorem MonoidHom.mem_ker_evalMonoidHom {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]
    {i : ι} {x : ∀ i, M i} : x ∈ (Pi.evalMonoidHom M i).ker ↔ x i = 1 := by
  rw [MonoidHom.mem_ker, Pi.evalMonoidHom_apply]

/-- A unit lies in the kernel of `Units.map f` exactly when `f` sends its value to one. -/
theorem Units.mem_ker_map {M N : Type*} [Monoid M] [Monoid N] {f : M →* N} {u : Mˣ} :
    u ∈ (Units.map f).ker ↔ f u = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]

/-- The preimage of the image of a set under a group homomorphism is the product of the set with
the kernel. -/
@[to_additive /-- The preimage of the image of a set under a homomorphism of additive groups is the
sum of the set with the kernel. -/]
theorem MonoidHom.preimage_image_eq_mul_ker {G H : Type*} [Group G] [Group H] (f : G →* H)
    (s : Set G) : f ⁻¹' (f '' s) = s * (f.ker : Set G) := by
  ext x
  simp only [Set.mem_mul, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨a, ha, hax⟩
    exact ⟨a, ha, a⁻¹ * x, by rw [map_mul, map_inv, hax, inv_mul_cancel], mul_inv_cancel_left a x⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, by rw [map_mul, hb, mul_one]⟩

/-- A homomorphism with finite kernel still has finite kernel when it is restricted to a subgroup
of its source and to a submonoid of its target. -/
@[to_additive /-- An additive homomorphism with finite kernel still has finite kernel when it is
restricted to an additive subgroup of its source and to an additive submonoid of its target. -/]
instance MonoidHom.finite_ker_codRestrict_domRestrict {G M S : Type*} [Group G] [MulOneClass M]
    [SetLike S M] [SubmonoidClass S M] (f : G →* M) [Finite f.ker] (K : Subgroup G) (s : S)
    (h : ∀ x : K, f.domRestrict K x ∈ s) : Finite ((f.domRestrict K).codRestrict s h).ker := by
  have hker : ((f.domRestrict K).codRestrict s h).ker = f.ker.subgroupOf K :=
    SetLike.ext fun _ ↦ Subtype.ext_iff
  rw [hker]
  exact ((Set.toFinite (f.ker : Set G)).preimage Subtype.val_injective.injOn).to_subtype
