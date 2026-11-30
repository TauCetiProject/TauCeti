/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SelfSlide.CyclicQuotient
public import TauCeti.Geometry.Symplectic.Floer.Seamed.TorusClassCover

/-!
# Finite cyclic covers of a space of seamed paths

Let `φ` be a homeomorphism of a space `F`, let `C` be the path component of a `φ`-seamed path `γ₀`
in the space of seamed paths, and let `H ⊆ H₂(Y_φ; ℤ)` be the group of classes of the tori swept
out by loops of seamed paths at `γ₀` (`TauCeti.Floer.seamedTorusClassGroup`). An integral
homomorphism `ν : H → ℤ` and a modulus `m` give the **cyclic torus class**

`π_m ∘ ν ∘ im : π₁(C, γ₀) → ℤ/m`,

the torus class of a loop read through `ν` and reduced modulo `m`
(`TauCeti.Floer.cyclicTorusClassHom`). The **cyclic torus-class cover**
`TauCeti.Floer.CyclicTorusClassCover γ₀ ν m` is the connected covering space of `C` attached to its
kernel. These are the finite cyclic covers with monodromy `π_m ∘ ν ∘ im` used to break self-slides
in Floer–Novikov torsion: when `ν` takes the value `d` on a slide class `A` and `m` does not divide
`d`, a loop of class `A` does not close up in the cover, so a self-slide to a deck translate
becomes a slide between distinct generators upstairs.

**Lifting.** A loop of seamed paths lifts to a loop of the cover exactly when `m` divides the value
of `ν` on the torus it sweeps out (`TauCeti.Floer.mem_range_mapOfEq_cyclicTorusClassCoverProj_iff`);
more precisely, transport around a loop `a` fixes a point of the cover, any point, exactly when `m`
divides `ν` of the torus class of `a` (`TauCeti.Floer.CyclicTorusClassCover.mk_smul_eq_mk_iff`).
Loops sweeping out torsion classes always lift
(`TauCeti.Floer.pi1MulEquivFundamentalGroup_mem_cyclicTorusClassCoverSubgroup_of_mem_torsion`): the
covers kill the finite torsion subgroup of `H`. The torus-class cover covers every cyclic
torus-class cover (`TauCeti.Floer.exists_isCoveringMap_cyclicTorusClassCoverProj_comp_eq`).

**Deck group and degree.** The cover is regular, with deck group the actual image of the cyclic
torus class in `ℤ/m` (`TauCeti.Floer.cyclicTorusClassGroup`,
`TauCeti.Floer.cyclicTorusClassCoverDeckEquiv`), which is the image of `ν` reduced modulo `m`
(`TauCeti.Floer.cyclicTorusClassGroup_eq_map_range`). Its degree is the order of that image
(`TauCeti.Floer.card_cyclicTorusClassCoverProj_fiber`). Only when the reduction of `ν` is onto, for
instance when `ν` is primitive (onto `ℤ`), is the cover a connected cover of degree `m` with deck
group `ℤ/m` (`TauCeti.Floer.card_cyclicTorusClassCoverProj_fiber_of_surjective`,
`TauCeti.Floer.cyclicTorusClassCoverDeckEquivOfSurjective`). For a nonprimitive `ν` with
`ν(H) = 4ℤ` and `m = 2` the image is trivial and the connected cover has degree `1`.

**Slide-breaking covers.** When `H` is finitely generated, as it is when `F` has finite CW type,
for instance when it is a compact manifold, every class `A ∈ H` of infinite order has a primitive
`ν` with `ν(A) = div(A)`, the divisibility of `A` in `H` modulo torsion. For every modulus `m` the
cover attached to `ν` and `m` is connected of degree `m`, and a loop of class `A` lifts to a loop
of it exactly when `m` divides `div(A)`
(`TauCeti.Floer.exists_cyclicTorusClassCover_of_notMem_torsion`). For `div(A) = 2` the cover of
degree `3` breaks the slide, while that of degree `2` does not.

## Main definitions

* `TauCeti.Floer.cyclicTorusClassHom γ₀ ν m`: the cyclic torus class `π_m ∘ ν ∘ im`.
* `TauCeti.Floer.cyclicTorusClassGroup γ₀ ν m`: its image in `ℤ/m`.
* `TauCeti.Floer.cyclicTorusClassCoverSubgroup γ₀ ν m`: its kernel, read in `π₁(C, γ₀)`.
* `TauCeti.Floer.CyclicTorusClassCover`, `TauCeti.Floer.cyclicTorusClassCoverProj`: the cyclic
  torus-class cover and its projection to `C`.
* `TauCeti.Floer.cyclicTorusClassCoverDeckEquiv`: its deck group is the image of the cyclic torus
  class.

## Main results

* `TauCeti.Floer.mem_range_mapOfEq_cyclicTorusClassCoverProj_iff`,
  `TauCeti.Floer.CyclicTorusClassCover.mk_smul_eq_mk_iff`: the lifting criterion.
* `TauCeti.Floer.card_cyclicTorusClassCoverProj_fiber`,
  `TauCeti.Floer.card_cyclicTorusClassCoverProj_fiber_of_surjective`: the degree of the cover.
* `TauCeti.Floer.exists_cyclicTorusClassCover_of_notMem_torsion`: the slide-breaking covers of a
  class of infinite order.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002), §3,
  on the finite cyclic covers in the self-slide argument.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1, on the covering spaces of the space of
  sections of the mapping torus.
-/

public section

noncomputable section

open AlgebraicTopology TauCeti.UniversalCover

namespace TauCeti.Floer

variable {F : Type} [TopologicalSpace F] {φ : F ≃ₜ F} (γ₀ : SeamedPath φ)
  (ν : seamedTorusClassGroup γ₀ →+ ℤ) (m : ℕ)

/-! ### The cyclic torus class -/

/-- **The cyclic torus class** `π_m ∘ ν ∘ im : π₁(C, γ₀) → ℤ/m` of an integral homomorphism `ν` on
the group of swept classes: the class of the torus swept out by a loop of seamed paths at `γ₀`,
read through `ν` and reduced modulo `m`. -/
def cyclicTorusClassHom :
    Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀)) →+ ZMod m :=
  (ν.castZMod m).comp (seamedTorusClass γ₀)

@[simp]
theorem cyclicTorusClassHom_apply
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    cyclicTorusClassHom γ₀ ν m a = (ν (seamedTorusClass γ₀ a) : ZMod m) := by
  rw [cyclicTorusClassHom, AddMonoidHom.comp_apply, AddMonoidHom.castZMod_apply]

/-- The cyclic torus class of a loop vanishes exactly when `m` divides the value of `ν` on the
torus the loop sweeps out. -/
theorem cyclicTorusClassHom_eq_zero_iff
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    cyclicTorusClassHom γ₀ ν m a = 0 ↔ (m : ℤ) ∣ ν (seamedTorusClass γ₀ a) := by
  rw [cyclicTorusClassHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The cyclic torus class is onto when the reduction of `ν` modulo `m` is, for instance when `ν`
is onto `ℤ`. -/
theorem cyclicTorusClassHom_surjective (hν : Function.Surjective (ν.castZMod m)) :
    Function.Surjective (cyclicTorusClassHom γ₀ ν m) :=
  hν.comp (seamedTorusClass_surjective γ₀)

/-- **The image of the cyclic torus class** in `ℤ/m`: the deck group of the cyclic torus-class
cover. -/
def cyclicTorusClassGroup : AddSubgroup (ZMod m) :=
  (cyclicTorusClassHom γ₀ ν m).range

/-- The image of the cyclic torus class is the image of `ν` reduced modulo `m`, every swept class
being the torus class of a loop. -/
theorem cyclicTorusClassGroup_eq_map_range :
    cyclicTorusClassGroup γ₀ ν m = ν.range.map (Int.castAddHom (ZMod m)) := by
  ext x
  simp only [cyclicTorusClassGroup, AddMonoidHom.mem_range, AddSubgroup.mem_map,
    cyclicTorusClassHom_apply, Int.coe_castAddHom, exists_exists_eq_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨A, rfl⟩
    obtain ⟨a, rfl⟩ := seamedTorusClass_surjective γ₀ A
    exact ⟨a, rfl⟩

/-- When the reduction of `ν` modulo `m` is onto, the image of the cyclic torus class is all of
`ℤ/m`. -/
theorem cyclicTorusClassGroup_eq_top (hν : Function.Surjective (ν.castZMod m)) :
    cyclicTorusClassGroup γ₀ ν m = ⊤ :=
  AddMonoidHom.range_eq_top.2 (cyclicTorusClassHom_surjective γ₀ ν m hν)

/-- **The cyclic torus class onto its image.** -/
def cyclicTorusClass :
    Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀)) →+
      cyclicTorusClassGroup γ₀ ν m :=
  (cyclicTorusClassHom γ₀ ν m).rangeRestrict

@[simp]
theorem coe_cyclicTorusClass
    (a : Additive (HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))) :
    (cyclicTorusClass γ₀ ν m a : ZMod m) = cyclicTorusClassHom γ₀ ν m a :=
  (rfl)

theorem cyclicTorusClass_surjective : Function.Surjective (cyclicTorusClass γ₀ ν m) :=
  AddMonoidHom.rangeRestrict_surjective _

/-! ### The subgroup of the cyclic torus-class cover -/

/-- **The subgroup of the cyclic torus-class cover**: the classes in the fundamental group of the
path component of `γ₀` of the loops of seamed paths whose cyclic torus class vanishes, the loops
on whose swept torus `ν` takes a value divisible by `m`. -/
def cyclicTorusClassCoverSubgroup :
    Subgroup (FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :=
  additiveKerSubgroup (pathComponentSelf γ₀) (cyclicTorusClass γ₀ ν m)

/-- A class of the fundamental group of the path component of `γ₀` lies in the subgroup of the
cyclic torus-class cover exactly when `m` divides the value of `ν` on the torus it sweeps out. -/
@[simp]
theorem mem_cyclicTorusClassCoverSubgroup_iff
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :
    g ∈ cyclicTorusClassCoverSubgroup γ₀ ν m ↔
      (m : ℤ) ∣ ν (seamedTorusClass γ₀
        (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g))) := by
  rw [cyclicTorusClassCoverSubgroup, mem_additiveKerSubgroup_iff, ← ZeroMemClass.coe_eq_zero,
    coe_cyclicTorusClass, cyclicTorusClassHom_eq_zero_iff]

/-- The subgroup of the cyclic torus-class cover is normal, being the kernel of a
homomorphism. -/
instance cyclicTorusClassCoverSubgroup_normal : (cyclicTorusClassCoverSubgroup γ₀ ν m).Normal :=
  additiveKerSubgroup_normal _ _

/-- **Loops sweeping out torsion classes lie in the subgroup of every cyclic torus-class cover**:
the cyclic torus class factors through `ν`, which kills torsion. -/
theorem pi1MulEquivFundamentalGroup_mem_cyclicTorusClassCoverSubgroup_of_mem_torsion
    {a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀)}
    (ha : seamedTorusClass γ₀ (Additive.ofMul a) ∈ AddCommGroup.torsion _) :
    HomotopyGroup.pi1MulEquivFundamentalGroup a ∈ cyclicTorusClassCoverSubgroup γ₀ ν m := by
  rw [mem_cyclicTorusClassCoverSubgroup_iff, MulEquiv.symm_apply_apply,
    ← AddMonoidHom.mem_ker_castZMod_iff]
  exact ν.torsion_le_ker_castZMod m ha

/-- A loop sweeping out a null-homologous torus has vanishing cyclic torus class: the subgroup of
the torus-class cover lies in that of every cyclic torus-class cover. -/
theorem torusClassCoverSubgroup_le_cyclicTorusClassCoverSubgroup :
    torusClassCoverSubgroup γ₀ ≤ cyclicTorusClassCoverSubgroup γ₀ ν m := fun g hg ↦ by
  rw [mem_torusClassCoverSubgroup_iff, ← coe_seamedTorusClass, ZeroMemClass.coe_eq_zero] at hg
  rw [mem_cyclicTorusClassCoverSubgroup_iff, hg, map_zero]
  exact dvd_zero _

/-! ### The cyclic torus-class cover -/

/-- **The cyclic torus-class cover** of the path component `C` of a seamed path `γ₀`, attached to an
integral homomorphism `ν` on the group of swept classes and a modulus `m`: the connected covering
space of `C` attached to the kernel of the cyclic torus class `π_m ∘ ν ∘ im`. A point over `γ` is a
homotopy class of paths in `C` from `γ₀` to `γ`, modulo the loops of seamed paths on whose swept
torus `ν` takes a value divisible by `m`. -/
abbrev CyclicTorusClassCover : Type :=
  SubgroupQuotient (pathComponentSelf γ₀) (cyclicTorusClassCoverSubgroup γ₀ ν m)

/-- The projection of the cyclic torus-class cover to the path component of `γ₀`. -/
abbrev cyclicTorusClassCoverProj : CyclicTorusClassCover γ₀ ν m → pathComponent γ₀ :=
  subgroupQuotientProj (pathComponentSelf γ₀) (cyclicTorusClassCoverSubgroup γ₀ ν m)

section Covering

variable [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

/-- **The cyclic torus-class cover is a covering space** of the path component of `γ₀`, when that
component is locally path-connected and semilocally simply connected. -/
theorem isCoveringMap_cyclicTorusClassCoverProj :
    IsCoveringMap (cyclicTorusClassCoverProj γ₀ ν m) :=
  isCoveringMap_subgroupQuotientProj _ _

/-- **A loop of seamed paths lifts to a loop of the cyclic torus-class cover**, at its base point,
exactly when `m` divides the value of `ν` on the torus the loop sweeps out. -/
theorem mem_range_mapOfEq_cyclicTorusClassCoverProj_iff
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀)) :
    g ∈ (FundamentalGroup.mapOfEq
        ⟨cyclicTorusClassCoverProj γ₀ ν m, continuous_subgroupQuotientProj _ _⟩
        (subgroupQuotientProj_basepoint _ _)).range ↔
      (m : ℤ) ∣ ν (seamedTorusClass γ₀
        (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g))) := by
  rw [range_mapOfEq_subgroupQuotientProj, mem_cyclicTorusClassCoverSubgroup_iff]

/-- The cyclic torus-class cover is a regular covering of the path component of `γ₀`. -/
theorem isRegular_cyclicTorusClassCoverProj : Deck.IsRegular (cyclicTorusClassCoverProj γ₀ ν m) :=
  (isRegular_subgroupQuotientProj_iff_normal _ _).mpr inferInstance

/-- **The torus-class cover covers every cyclic torus-class cover**: there is a covering map
between them over the path component of `γ₀`, matching the distinguished points. -/
theorem exists_isCoveringMap_cyclicTorusClassCoverProj_comp_eq :
    ∃ g : C(TorusClassCover γ₀, CyclicTorusClassCover γ₀ ν m), IsCoveringMap g ∧
      g (SubgroupQuotient.basepoint _ _) = SubgroupQuotient.basepoint _ _ ∧
      cyclicTorusClassCoverProj γ₀ ν m ∘ g = torusClassCoverProj γ₀ :=
  (exists_isCoveringMap_subgroupQuotientProj_comp_eq_iff_le _ _ _).2
    (torusClassCoverSubgroup_le_cyclicTorusClassCoverSubgroup γ₀ ν m)

/-- **The deck group of the cyclic torus-class cover is the image of the cyclic torus class** in
`ℤ/m`: the cyclic torus class maps `π₁(C, γ₀)` onto its image with kernel
`cyclicTorusClassCoverSubgroup γ₀ ν m`. -/
def cyclicTorusClassCoverDeckEquiv :
    Multiplicative (cyclicTorusClassGroup γ₀ ν m) ≃* deck (cyclicTorusClassCoverProj γ₀ ν m) :=
  deckAdditiveKerEquiv _ (cyclicTorusClass γ₀ ν m) (cyclicTorusClass_surjective γ₀ ν m)

/-- The image of the cyclic torus class acts on the cyclic torus-class cover through its deck
group. -/
noncomputable instance instAddActionCyclicTorusClassCover :
    AddAction (cyclicTorusClassGroup γ₀ ν m) (CyclicTorusClassCover γ₀ ν m) :=
  Deck.addActionOfMulEquiv (cyclicTorusClassCoverDeckEquiv γ₀ ν m)

/-- The action of the image of the cyclic torus class preserves the projection of the cyclic
torus-class cover. -/
@[simp]
theorem cyclicTorusClassCoverProj_vadd (g : cyclicTorusClassGroup γ₀ ν m)
    (e : CyclicTorusClassCover γ₀ ν m) :
    cyclicTorusClassCoverProj γ₀ ν m (g +ᵥ e) = cyclicTorusClassCoverProj γ₀ ν m e :=
  Deck.proj_addActionOfMulEquiv_vadd (cyclicTorusClassCoverDeckEquiv γ₀ ν m) g e

/-- **Transporting a point of the cyclic torus-class cover around a loop of seamed paths adds its
cyclic torus class**: the cyclic torus class of `a ∈ π₁(C, γ₀)` acts on the cover as `a` acts on
the universal cover of `C`. -/
@[simp]
theorem cyclicTorusClass_vadd_mk
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : UniversalCover (pathComponentSelf γ₀)) :
    cyclicTorusClass γ₀ ν m (Additive.ofMul a) +ᵥ
        (Quotient.mk'' e : CyclicTorusClassCover γ₀ ν m) =
      Quotient.mk'' (HomotopyGroup.pi1MulEquivFundamentalGroup a • e) :=
  deckAdditiveKerEquiv_vadd_mk _ _ (cyclicTorusClass_surjective γ₀ ν m) a e

/-- **Each fibre of the cyclic torus-class cover is a torsor under the image of the cyclic torus
class**: the deck group of the regular cover acts simply transitively on every fibre. -/
noncomputable instance instAddTorsorCyclicTorusClassCoverFiber (γ : pathComponent γ₀) :
    AddTorsor (cyclicTorusClassGroup γ₀ ν m) (cyclicTorusClassCoverProj γ₀ ν m ⁻¹' {γ}) :=
  Deck.fiberAddTorsorOfMulEquiv (isCoveringMap_cyclicTorusClassCoverProj γ₀ ν m)
    (isRegular_cyclicTorusClassCoverProj γ₀ ν m) (cyclicTorusClassCoverDeckEquiv γ₀ ν m) γ

/-- The action of the image of the cyclic torus class on a fibre of the cyclic torus-class cover is
its action on the cover. -/
@[simp]
theorem CyclicTorusClassCover.coe_vadd_fiber {γ : pathComponent γ₀}
    (g : cyclicTorusClassGroup γ₀ ν m) (e : cyclicTorusClassCoverProj γ₀ ν m ⁻¹' {γ}) :
    ((g +ᵥ e : cyclicTorusClassCoverProj γ₀ ν m ⁻¹' {γ}) : CyclicTorusClassCover γ₀ ν m) =
      g +ᵥ (e : CyclicTorusClassCover γ₀ ν m) :=
  Deck.coe_fiberAddTorsorOfMulEquiv_vadd _ _ (cyclicTorusClassCoverDeckEquiv γ₀ ν m) g e

/-- The image of the cyclic torus class acts freely on the cyclic torus-class cover. -/
theorem CyclicTorusClassCover.vadd_eq_self_iff (g : cyclicTorusClassGroup γ₀ ν m)
    (e : CyclicTorusClassCover γ₀ ν m) : g +ᵥ e = e ↔ g = 0 := by
  let e' : cyclicTorusClassCoverProj γ₀ ν m ⁻¹' {cyclicTorusClassCoverProj γ₀ ν m e} := ⟨e, rfl⟩
  rw [← vadd_right_cancel_iff e', zero_vadd, ← Subtype.coe_inj,
    CyclicTorusClassCover.coe_vadd_fiber]

/-- **Transport around a loop of seamed paths fixes a point of the cyclic torus-class cover exactly
when `m` divides the value of `ν` on the torus the loop sweeps out.** This holds at every point of
the cover, not only at the base point. When it fails, the lift of the loop joins two distinct
points of a fibre. -/
theorem CyclicTorusClassCover.mk_smul_eq_mk_iff
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : UniversalCover (pathComponentSelf γ₀)) :
    (Quotient.mk'' (HomotopyGroup.pi1MulEquivFundamentalGroup a • e) :
        CyclicTorusClassCover γ₀ ν m) = Quotient.mk'' e ↔
      (m : ℤ) ∣ ν (seamedTorusClass γ₀ (Additive.ofMul a)) := by
  rw [← cyclicTorusClass_vadd_mk, CyclicTorusClassCover.vadd_eq_self_iff,
    ← ZeroMemClass.coe_eq_zero, coe_cyclicTorusClass, cyclicTorusClassHom_eq_zero_iff]

/-- **The degree of the cyclic torus-class cover is the order of the image of the cyclic torus
class**: every fibre is a torsor under it. -/
theorem card_cyclicTorusClassCoverProj_fiber (γ : pathComponent γ₀) :
    Nat.card (cyclicTorusClassCoverProj γ₀ ν m ⁻¹' {γ}) =
      Nat.card (cyclicTorusClassGroup γ₀ ν m) := by
  obtain ⟨e, he⟩ := subgroupQuotientProj_surjective (pathComponentSelf γ₀)
    (cyclicTorusClassCoverSubgroup γ₀ ν m) γ
  exact Nat.card_congr (Equiv.vaddConst (⟨e, he⟩ : cyclicTorusClassCoverProj γ₀ ν m ⁻¹' {γ})).symm

/-- **The cyclic torus-class cover is a connected cover of degree `m`** when the reduction of `ν`
modulo `m` is onto, for instance when `ν` is onto `ℤ`. -/
theorem card_cyclicTorusClassCoverProj_fiber_of_surjective
    (hν : Function.Surjective (ν.castZMod m)) (γ : pathComponent γ₀) :
    Nat.card (cyclicTorusClassCoverProj γ₀ ν m ⁻¹' {γ}) = m := by
  rw [card_cyclicTorusClassCoverProj_fiber, cyclicTorusClassGroup_eq_top γ₀ ν m hν,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]

/-- **The deck group of the cyclic torus-class cover is `ℤ/m`** when the reduction of `ν` modulo
`m` is onto, for instance when `ν` is onto `ℤ`. -/
def cyclicTorusClassCoverDeckEquivOfSurjective (hν : Function.Surjective (ν.castZMod m)) :
    Multiplicative (ZMod m) ≃* deck (cyclicTorusClassCoverProj γ₀ ν m) :=
  ((AddEquiv.addSubgroupCongr (cyclicTorusClassGroup_eq_top γ₀ ν m hν)).trans
    AddSubgroup.topEquiv).symm.toMultiplicative.trans (cyclicTorusClassCoverDeckEquiv γ₀ ν m)

/-- The deck transformation of the cyclic torus class of a loop `a`, for `ν` with onto reduction
modulo `m`, acts on the cover through the action of `a` on the universal cover of the path
component of `γ₀`. -/
@[simp]
theorem cyclicTorusClassCoverDeckEquivOfSurjective_apply_mk
    (hν : Function.Surjective (ν.castZMod m))
    (a : HomotopyGroup (Fin 1) (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : UniversalCover (pathComponentSelf γ₀)) :
    (cyclicTorusClassCoverDeckEquivOfSurjective γ₀ ν m hν
        (Multiplicative.ofAdd (ν (seamedTorusClass γ₀ (Additive.ofMul a)) : ZMod m))).val
        (Quotient.mk'' e) =
      Quotient.mk'' (HomotopyGroup.pi1MulEquivFundamentalGroup a • e) := by
  rw [← cyclicTorusClassHom_apply]
  -- the identification of `ℤ/m` with the image `⊤` sends `x` to `⟨x, _⟩`, which is the cyclic
  -- torus class of `a` restricted to its range
  exact deckAdditiveKerEquiv_apply_mk _ _ (cyclicTorusClass_surjective γ₀ ν m) a e

variable {γ₀} in
/-- **Slide-breaking cyclic covers of a class of infinite order.** Let the group of swept classes
be finitely generated, as it is when `F` has finite CW type, for instance when it is a compact
manifold (`TauCeti.Floer.fg_seamedTorusClassGroup_of_finiteCWType`), and let `A` be a swept class
of infinite order. There is an integral
homomorphism `ν` onto `ℤ` with `ν(A) = d > 0`, where `d` is the divisibility of `A` in the group of
swept classes modulo torsion, such that for every modulus `m` the cyclic torus-class cover of `ν`
and `m` is connected of degree `m`, and a loop of seamed paths of class `A` lifts to a loop of it
exactly when `m` divides `d`. So every `m` not dividing `d` breaks the slide class `A`. -/
theorem exists_cyclicTorusClassCover_of_notMem_torsion (hH : (seamedTorusClassGroup γ₀).FG)
    {A : seamedTorusClassGroup γ₀} (hA : A ∉ AddCommGroup.torsion (seamedTorusClassGroup γ₀)) :
    ∃ (d : ℕ) (ν : seamedTorusClassGroup γ₀ →+ ℤ), 0 < d ∧ Function.Surjective ν ∧ ν A = d ∧
      (∀ n : ℕ, (∃ x : seamedTorusClassGroup γ₀ ⧸ AddCommGroup.torsion (seamedTorusClassGroup γ₀),
        QuotientAddGroup.mk' (AddCommGroup.torsion (seamedTorusClassGroup γ₀)) A = n • x) ↔
          n ∣ d) ∧
      ∀ m : ℕ, (∀ γ, Nat.card (cyclicTorusClassCoverProj γ₀ ν m ⁻¹' {γ}) = m) ∧
        ∀ g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀),
          seamedTorusClass γ₀ (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)) =
            A →
          (g ∈ cyclicTorusClassCoverSubgroup γ₀ ν m ↔ m ∣ d) := by
  have : AddGroup.FG (seamedTorusClassGroup γ₀) := (AddGroup.fg_iff_addSubgroup_fg _).2 hH
  obtain ⟨d, ν, hd, hν, hνA, hdiv⟩ := exists_integral_coordinate_of_notMem_torsion hA
  refine ⟨d, ν, hd, hν, hνA, hdiv, fun m ↦
    ⟨card_cyclicTorusClassCoverProj_fiber_of_surjective γ₀ ν m (ν.castZMod_surjective m hν),
      fun g hg ↦ ?_⟩⟩
  rw [mem_cyclicTorusClassCoverSubgroup_iff, hg, hνA, Int.natCast_dvd_natCast]

end Covering

end TauCeti.Floer
