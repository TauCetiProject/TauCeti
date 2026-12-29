/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.Coprod.Factors

/-!
# Amalgamated products: non-injective maps, centralizers, and the amalgamation of groups

Mathlib's `Monoid.PushoutI φ` is defined for an arbitrary family of homomorphisms
`φ i : H →* G i`, and `Monoid.PushoutI.of_injective` shows that the factors `G i` embed in it when
every `φ i` is injective. This file records the converse obstruction: two elements of `H`
identified by one map `φ j` have the same image in the pushout, so a factor `G i` that embeds
forces `φ i` to identify them as well. In particular, if `φ i` is injective and some `φ j` is
not, then `G i` does not embed in the pushout.

This is the reason the boundary maps of a graph of groups are required to be injective: for the
data of an amalgam `A ∗_C B` with a non-injective map `C →* B` and an injective map `C →* A`, the
vertex group `A` does not embed in the amalgam, and the normal form theorem fails.

For a pushout of groups along `φ i : C →* G i`, the image `base φ c` of an element of `C` is also
the image of `φ i c` under the inclusion of `G i`, so the image of `C` lies in the image of every
factor. In particular, an element of a factor `G i` that centralizes the image of `C` in `G i`
commutes in the pushout with every element of the image of `C`.

Conversely, two injective homomorphisms `φ : C →* A` and `ψ : C →* B` of groups are completed to
a commutative square of injective homomorphisms into a group: the amalgamated product
`A ∗_C B`, in which both factors embed by the normal form theorem. This is the amalgamation
property of the class of groups. For instance, for `n ≠ 0` every element `g` of a group `G` becomes
an `n`-th power in some group containing `G`: in the dihedral group of order `2 · n · orderOf g`,
the power `rⁿ` of the rotation `r` of order `n · orderOf g` has the order of `g`, and `G` embeds in
its amalgam with that dihedral group along `g = rⁿ`. For `n = 2`, `r² = ⁅r, s⁆` with a reflection
`s`, so `g` also becomes a commutator.

## Main results

* `Monoid.PushoutI.apply_eq_apply_of_injective_of`: if `G i` embeds in the pushout, then `φ i`
  identifies every pair of elements identified by some `φ j`.
* `Monoid.PushoutI.not_injective_of`: if `φ i` is injective and `φ j` is not, then `G i` does not
  embed in the pushout.
* `Monoid.PushoutI.existsUnique_comp_eq_of_bijective_lift`: the universal property of the pushout,
  for a monoid that is identified with it by a bijective `Monoid.PushoutI.lift`.
* `Monoid.PushoutI.base_range_le_of_range`: the image of `C` in the pushout lies in the image of
  every factor.
* `Monoid.PushoutI.injective_of_injective_lift` and
  `Monoid.PushoutI.base_injective_of_injective_lift`: if the maps `φ i` are injective, an injective
  homomorphism of the pushout is injective on every factor and on the amalgamating group.
* `Monoid.PushoutI.range_inf_range_of_injective_lift`: if moreover the target is a group, the images
  of two distinct factors meet in the image of the amalgamating group.
* `Monoid.PushoutI.inf_eq_of_injective_lift`: if the amalgam of subgroups `P i` of a group over a
  common subgroup `Δ` embeds in the group, then `P i ⊓ P j = Δ` for `i ≠ j`.
* `Monoid.PushoutI.exists_sub_eq_of_injective_lift`: a function on a group containing an amalgam of
  two groups that is invariant under right translation by the amalgamating group is the difference
  of functions invariant under the two factors.
* `Monoid.PushoutI.commute_of_base_of_mem_centralizer`: an element of a factor centralizing the
  image of `C` commutes with the image of `C` in the pushout.
* `Monoid.PushoutI.exists_injective_comp_eq_comp`: two injective homomorphisms out of a group `C`
  are completed to a commutative square of injective homomorphisms.
* `Monoid.PushoutI.exists_injective_pow_eq`: for `n ≠ 0`, every element of a group is an `n`-th
  power in some group containing it.
* `Monoid.PushoutI.exists_injective_commutatorElement_eq`: every element of a group is a
  commutator in some group containing it.

## References

* J.-P. Serre, *Trees*, Chapter I, §1.1 and §1.2, Theorem 1 (the factors embed in the amalgam).
* B. H. Neumann, *Adjunction of elements to groups*, J. London Math. Soc. 18 (1943), 4–11
  (adjoining roots of elements by amalgamated products).
-/

public section

namespace Monoid.PushoutI

section Monoid

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Monoid (G i)] [Monoid H]
  {φ : ∀ i, H →* G i} {i : ι}

/-- If the factor `G i` embeds in the pushout of the maps `φ k : H →* G k`, then `φ i` identifies
any two elements of `H` that some map `φ j` identifies: both pairs of images are the images of
the same two elements of `H` in the pushout. -/
theorem apply_eq_apply_of_injective_of (hi : Function.Injective (of (φ := φ) i)) {j : ι}
    {x y : H} (hxy : φ j x = φ j y) : φ i x = φ i y :=
  hi <| by rw [of_apply_eq_base, of_apply_eq_base, ← of_apply_eq_base φ j, hxy, of_apply_eq_base]

/-- If `φ i` is injective and some `φ j` is not, then the factor `G i` does not embed in the
pushout of the maps `φ k : H →* G k`. -/
theorem not_injective_of (hi : Function.Injective (φ i)) {j : ι}
    (hj : ¬ Function.Injective (φ j)) : ¬ Function.Injective (of (φ := φ) i) :=
  fun h => hj fun _ _ hxy => hi (apply_eq_apply_of_injective_of h hxy)

/-- **The universal property of a monoid identified with a pushout.** If homomorphisms
`f i : G i →* K` and `k : H →* K` that agree on `H` induce an isomorphism of the pushout with `K`,
then homomorphisms `g i : G i →* M` that agree on `H` extend to a unique homomorphism `K →* M`. -/
theorem existsUnique_comp_eq_of_bijective_lift [Nonempty ι] {K M : Type*} [Monoid K] [Monoid M]
    {f : ∀ i, G i →* K} {k : H →* K} {hf : ∀ i, (f i).comp (φ i) = k}
    (h : Function.Bijective (lift f k hf)) {g : ∀ i, G i →* M} {l : H →* M}
    (hg : ∀ i, (g i).comp (φ i) = l) : ∃! χ : K →* M, ∀ i, χ.comp (f i) = g i := by
  let e := MulEquiv.ofBijective _ h
  have he (i : ι) (x : G i) : e (of i x) = f i x := lift_of f k hf x
  refine ⟨(lift g l hg).comp e.symm.toMonoidHom, fun i ↦ MonoidHom.ext fun x ↦ ?_, fun χ hχ ↦ ?_⟩
  · simp [← he]
  · have : χ.comp e.toMonoidHom = lift g l hg := hom_ext_nonempty fun i ↦ MonoidHom.ext fun x ↦ by
      simp [he, ← hχ]
    exact MonoidHom.ext fun x ↦ by simp [← this]

end Monoid

section Group

variable {ι : Type*} {G : ι → Type*} {C : Type*} [∀ i, Group (G i)] [Group C]
  {φ : ∀ i, C →* G i}

/-- The image of the amalgamating group in the pushout lies in the image of every factor. -/
theorem base_range_le_of_range (i : ι) : (base φ).range ≤ (of (φ := φ) i).range := by
  rintro _ ⟨c, rfl⟩
  exact ⟨φ i c, of_apply_eq_base φ i c⟩

/-- If the maps `φ i : C →* G i` are injective, then any homomorphism of the pushout that is
injective restricts to injective homomorphisms `f i` of the factors. In particular the factors embed
in every monoid that the `f i` present as an amalgam. -/
theorem injective_of_injective_lift (hφ : ∀ i, Function.Injective (φ i)) {K : Type*} [Monoid K]
    {f : ∀ i, G i →* K} {k : C →* K} {hf : ∀ i, (f i).comp (φ i) = k}
    (h : Function.Injective (lift f k hf)) (i : ι) : Function.Injective (f i) := by
  have hi : ⇑(f i) = lift f k hf ∘ of i := funext fun x ↦ (lift_of f k hf x).symm
  exact hi ▸ h.comp (of_injective hφ i)

/-- If the maps `φ i : C →* G i` are injective, then any homomorphism of the pushout that is
injective restricts to an injective homomorphism `k` of the amalgamating group. -/
theorem base_injective_of_injective_lift (hφ : ∀ i, Function.Injective (φ i)) {K : Type*}
    [Monoid K] {f : ∀ i, G i →* K} {k : C →* K} {hf : ∀ i, (f i).comp (φ i) = k}
    (h : Function.Injective (lift f k hf)) : Function.Injective k := by
  have hk : ⇑k = lift f k hf ∘ base φ := funext fun x ↦ (lift_base f k hf x).symm
  exact hk ▸ h.comp (base_injective hφ)

/-- If the maps `φ i : C →* G i` are injective and homomorphisms `f i : G i →* K` induce an
injective homomorphism of the pushout into a group `K`, then the images of two distinct factors meet
exactly in the image of the amalgamating group. This is
`Monoid.PushoutI.inf_of_range_eq_base_range` for the groups that the `f i` present as an
amalgam. -/
theorem range_inf_range_of_injective_lift (hφ : ∀ i, Function.Injective (φ i)) {K : Type*} [Group K]
    {f : ∀ i, G i →* K} {k : C →* K} {hf : ∀ i, (f i).comp (φ i) = k}
    (h : Function.Injective (lift f k hf)) {i j : ι} (hij : i ≠ j) :
    (f i).range ⊓ (f j).range = k.range := by
  have hof (i : ι) : (f i).range = (of i).range.map (lift f k hf) := by
    rw [← MonoidHom.range_comp]
    exact congrArg _ (MonoidHom.ext fun x ↦ (lift_of f k hf x).symm)
  have hbase : k.range = (base φ).range.map (lift f k hf) := by
    rw [← MonoidHom.range_comp]
    exact congrArg _ (MonoidHom.ext fun x ↦ (lift_base f k hf x).symm)
  rw [hof, hof, hbase, ← inf_of_range_eq_base_range hφ hij, Subgroup.map_inf _ _ _ h]

/-- If the amalgam of subgroups `P i ≤ Γ` over a common subgroup `Δ` embeds in `Γ`, then two
distinct factors `P i` and `P j` meet exactly in `Δ`. -/
theorem inf_eq_of_injective_lift {K : Type*} [Group K] {Γ Δ : Subgroup K} {P : ι → Subgroup K}
    (hΔ : ∀ i, Δ ≤ P i) (hP : ∀ i, P i ≤ Γ) (hΔΓ : Δ ≤ Γ)
    (h : Function.Injective (lift (φ := fun i ↦ Subgroup.inclusion (hΔ i))
      (fun i ↦ Subgroup.inclusion (hP i)) (Subgroup.inclusion hΔΓ) fun _ ↦ rfl))
    {i j : ι} (hij : i ≠ j) : P i ⊓ P j = Δ := by
  have hr := range_inf_range_of_injective_lift (fun i ↦ Subgroup.inclusion_injective (hΔ i)) h hij
  simp only [Subgroup.inclusion_range] at hr
  rw [← Subgroup.map_subgroupOf_eq_of_le (inf_le_left.trans (hP i) : P i ⊓ P j ≤ Γ),
    ← Subgroup.map_subgroupOf_eq_of_le hΔΓ, ← hr]
  exact congrArg _ (Subgroup.comap_inf _ _ _)

/-- Let homomorphisms `j b : K b →* G`, for `b : Bool`, agree on `H` and induce an injective
homomorphism of the amalgamated product of `K false` and `K true` over `H` into `G`. A function on
`G` with values in an additive commutative group that is invariant under right translation by `H` is
the difference of a function invariant under `K false` and a function invariant under `K true`. The
maps `φ b : H →* K b` need not be injective. -/
theorem exists_sub_eq_of_injective_lift {G H X : Type*} {K : Bool → Type*} [Group G]
    [Group H] [∀ b, Group (K b)] [AddCommGroup X] {φ : ∀ b, H →* K b} {j : ∀ b, K b →* G}
    {c : H →* G} {hjc : ∀ b, (j b).comp (φ b) = c}
    (h : Function.Injective (lift j c hjc)) (f : G → X) (hf : ∀ g x, f (g * c x) = f g) :
    ∃ a : Bool → G → X, (∀ b g x, a b (g * j b x) = a b g) ∧
      ∀ g, a false g - a true g = f g := by
  -- `G` acts on `G × X` by right translation of `G`; conjugate this action on the factor `K b`
  -- by the shear of `δ b`. The two actions agree on `H`, so they glue to an action `L` of the
  -- amalgam. The orbits of the points `(r, 0)`, for representatives `r` of the cosets of the image
  -- of the amalgam, form the graph of `a true`.
  let δ (b : Bool) : G → X := cond b 0 f
  have hδ (b g x) : δ b (g * c x) = δ b g := by cases b <;> simp [δ, hf]
  let T : G →* Equiv.Perm (G × X) :=
    { toFun g := (Equiv.mulRight g⁻¹).prodCongr (Equiv.refl X)
      map_one' := by ext <;> simp
      map_mul' g g' := by ext <;> simp [mul_assoc] }
  let S (b : Bool) : Equiv.Perm (G × X) := (Equiv.refl G).prodShear fun g ↦ Equiv.addRight (δ b g)
  let P (b : Bool) : K b →* Equiv.Perm (G × X) :=
    (MulAut.conj (S b)⁻¹).toMonoidHom.comp (T.comp (j b))
  have hP (b x g v) : P b x (g, v) = (g * (j b x)⁻¹, v + δ b g - δ b (g * (j b x)⁻¹)) := by
    simp [P, T, S, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.prodShear, sub_eq_add_neg]
  let L : PushoutI φ →* Equiv.Perm (G × X) := lift P (T.comp c) fun b ↦ by
    ext x ⟨g, v⟩ : 2
    have hx : (j b (φ b x))⁻¹ = c x⁻¹ := by rw [← hjc b]; simp
    rw [MonoidHom.comp_apply, hP, hx, hδ, add_sub_cancel_right]
    simp [T]
  have hL (q : PushoutI φ) : ∀ y, (L q y).1 = y.1 * (lift j c hjc q)⁻¹ := by
    induction q using PushoutI.induction_on with
    | of b x => intro y; simp [L, hP]
    | base x => intro y; simp [L, T]
    | mul x y hx hy => intro z; simp [hx, hy, mul_assoc]
  let r (g : G) : G := (g : G ⧸ (lift j c hjc).range).out
  choose q hq using fun g ↦ show ∃ q, r g * lift j c hjc q = g by
    obtain ⟨⟨_, q, rfl⟩, hq⟩ := QuotientGroup.mk_out_eq_mul (lift j c hjc).range g
    exact ⟨q⁻¹, by simp [r, hq]⟩
  let a (g : G) : X := (L (q g)⁻¹ (r g, 0)).2
  have ha (b g x) : a (g * j b x) = a g + δ b g - δ b (g * j b x) := by
    have h₁ : L (q g)⁻¹ (r g, 0) = (g, a g) := Prod.ext ((hL _ _).trans (by simp [hq])) rfl
    have hr : r (g * j b x) = r g :=
      congrArg Quotient.out (QuotientGroup.eq.2 ⟨(of b x)⁻¹, by simp⟩)
    have hqj : q (g * j b x) = q g * of b x := h <| mul_left_cancel (a := r g) <| by
      rw [map_mul, ← mul_assoc, hq, lift_of, ← hr, hq]
    have h₂ : L (q (g * j b x))⁻¹ (r (g * j b x), 0) = P b x⁻¹ (g, a g) := by
      rw [hr, hqj, mul_inv_rev, ← map_inv, map_mul, Equiv.Perm.mul_apply, h₁, lift_of]
    exact (congrArg Prod.snd h₂).trans (by rw [hP, map_inv, inv_inv])
  refine ⟨fun b g ↦ a g + δ b g, fun b g x ↦ ?_, fun g ↦ ?_⟩
  · exact (congrArg (· + _) (ha b g x)).trans (sub_add_cancel _ _)
  · simp [δ]

/-- An element of a factor centralizing the image of the amalgamating group commutes in the
pushout with every element of the image of the amalgamating group. -/
theorem commute_of_base_of_mem_centralizer {i : ι} {z : G i}
    (hz : z ∈ Subgroup.centralizer (Set.range (φ i))) (c : C) :
    Commute (of (φ := φ) i z) (base φ c) := by
  rw [← of_apply_eq_base φ i]
  exact (Commute.map (Subgroup.mem_centralizer_iff.mp hz (φ i c) ⟨c, rfl⟩) (of i)).symm

end Group

section Amalgamation

universe u v w

/-- **Amalgamation of groups.** Two injective homomorphisms `φ : C →* A` and `ψ : C →* B` of groups
are completed to a commutative square by two injective homomorphisms `α : A →* P` and
`β : B →* P` into a group `P`, the amalgamated product `A ∗_C B`. -/
theorem exists_injective_comp_eq_comp {A : Type u} {B : Type v} {C : Type w} [Group A] [Group B]
    [Group C] {φ : C →* A} {ψ : C →* B} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    ∃ (P : Type (max u v w)) (_ : Group P) (α : A →* P) (β : B →* P),
      Function.Injective α ∧ Function.Injective β ∧ α.comp φ = β.comp ψ := by
  let χ (i : Bool) : C →* Monoid.Coprod.Factors A B i :=
    Bool.rec (motive := fun i => C →* Monoid.Coprod.Factors A B i)
      ((MulEquiv.ulift.symm : A ≃* ULift.{v} A).toMonoidHom.comp φ)
      ((MulEquiv.ulift.symm : B ≃* ULift.{u} B).toMonoidHom.comp ψ) i
  have hχ (i : Bool) : Function.Injective (χ i) := by
    cases i
    · exact MulEquiv.ulift.symm.injective.comp hφ
    · exact MulEquiv.ulift.symm.injective.comp hψ
  refine ⟨PushoutI χ, inferInstance,
    (of (φ := χ) false).comp (MulEquiv.ulift.symm : A ≃* ULift.{v} A).toMonoidHom,
    (of (φ := χ) true).comp (MulEquiv.ulift.symm : B ≃* ULift.{u} B).toMonoidHom,
    (of_injective hχ false).comp MulEquiv.ulift.symm.injective,
    (of_injective hχ true).comp MulEquiv.ulift.symm.injective, ?_⟩
  ext c
  exact (of_apply_eq_base χ false c).trans (of_apply_eq_base χ true c).symm

open DihedralGroup Subgroup

open scoped commutatorElement

/-- For `n ≠ 0`, a group `G` embeds in a group `P` that receives the dihedral group of order
`2 · n · orderOf g` by a homomorphism sending `rⁿ` to `g`, where `r` is the rotation `r 1`, of
order `n · orderOf g`: the amalgamated product of `G` and the dihedral group along `g = rⁿ`. -/
private theorem exists_injective_dihedral {G : Type u} [Group G] {n : ℕ} (hn : n ≠ 0) (g : G) :
    ∃ (P : Type u) (_ : Group P) (ι : G →* P) (β : DihedralGroup (n * orderOf g) →* P),
      Function.Injective ι ∧ β (r 1 ^ n) = ι g := by
  have hord : orderOf g = orderOf (r 1 ^ n : DihedralGroup (n * orderOf g)) := by
    rw [orderOf_pow' _ hn, orderOf_r_one, Nat.gcd_mul_right_left,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]
  -- the embedding `⟨g⟩ →* D`, `g ↦ rⁿ`
  let ψ := (zpowers _).subtype.comp (zpowersMulEquivOfOrderOfEq hord).toMonoidHom
  have hψ : Function.Injective ψ := (zpowers _).subtype_injective.comp (MulEquiv.injective _)
  obtain ⟨P, _, α, β, hα, -, h⟩ := exists_injective_comp_eq_comp (zpowers g).subtype_injective hψ
  exact ⟨P, _, α, β, hα, by simpa [ψ] using (DFunLike.congr_fun h ⟨g, mem_zpowers g⟩).symm⟩

/-- For `n ≠ 0`, every element of a group `G` is an `n`-th power in a group containing `G`:
`g = rⁿ` in the amalgamated product of `G` and a dihedral group along `g = rⁿ`. -/
theorem exists_injective_pow_eq {G : Type u} [Group G] {n : ℕ} (hn : n ≠ 0) (g : G) :
    ∃ (P : Type u) (_ : Group P) (ι : G →* P), Function.Injective ι ∧ ∃ a : P, a ^ n = ι g := by
  obtain ⟨P, _, ι, β, hι, h⟩ := exists_injective_dihedral hn g
  exact ⟨P, _, ι, hι, β (r 1), by rw [← map_pow, h]⟩

/-- Every element of a group `G` is a commutator in a group containing `G`: `g = r² = ⁅r, s⁆` in
the amalgamated product of `G` and a dihedral group along `g = r²`, where `s` is a reflection. -/
theorem exists_injective_commutatorElement_eq {G : Type u} [Group G] (g : G) :
    ∃ (P : Type u) (_ : Group P) (ι : G →* P), Function.Injective ι ∧ ∃ a b : P, ⁅a, b⁆ = ι g := by
  obtain ⟨P, _, ι, β, hι, h⟩ := exists_injective_dihedral two_ne_zero g
  have hrs : ⁅(r 1 : DihedralGroup (2 * orderOf g)), (sr 0 : DihedralGroup (2 * orderOf g))⁆ =
      r 1 ^ 2 := by
    simp only [commutatorElement_def, inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr, sq, r_mul_r]
    congr 1
    ring
  exact ⟨P, _, ι, hι, β (r 1), β (sr 0), by rw [← map_commutatorElement, hrs, h]⟩

end Amalgamation

end Monoid.PushoutI
