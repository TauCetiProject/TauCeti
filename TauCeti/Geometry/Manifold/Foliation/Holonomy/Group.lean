/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Isotropy
public import TauCeti.Geometry.Manifold.Foliation.Holonomy.Groupoid
public import TauCeti.Order.Filter.Germ

/-!
# Holonomy groups of leaves

Let `ι : N → M` be a `C¹` transversal of a foliation `F`, and `z` an interior point of `N`. The
**holonomy group** `F.holonomyGroup hι hz` of the leaf through `ι z` consists of the holonomy germs
at `z`, from `ι` to itself, of the leafwise loops at `ι z`. It is a subgroup of the group of
invertible germs at `z` of self-maps of `N` fixing `z`, the units of the monoid
`Filter.Germ.End (𝓝 z)`. Concatenation of loops gives composition of germs and reversal gives the
inverse germ, by the functoriality of holonomy germs.

The holonomy group is the isotropy group of the holonomy groupoid, with the isotropy product
`g * h = h ≫ g` of `TauCeti.Isotropy`. At an object `x` with `x.as = ι z`, the holonomy germs of the
isotropy arrows form an injective group homomorphism
`TauCeti.Foliation.HolonomyGroupoid.holonomyHom` whose range is the holonomy group
(`TauCeti.Foliation.HolonomyGroupoid.range_holonomyHom`), which gives the isomorphism
`TauCeti.Foliation.HolonomyGroupoid.isotropyMulEquivHolonomyGroup`.

Transporting the conjugation of isotropy groups along an arrow `f : x ⟶ y` of the holonomy
groupoid gives an isomorphism between the holonomy groups at `x` and `y`, on any transversals
through them (`TauCeti.Foliation.HolonomyGroupoid.holonomyGroupConj`). It is conjugation by the
holonomy germ of `f`: it sends `u` to the germ `u'` with `u' ∘ hol(f) = hol(f) ∘ u`
(`TauCeti.Foliation.HolonomyGroupoid.germ_holonomyGroupConj_compTendsto'`). Taking `f` the class of
a leafwise path shows that the holonomy groups at two points of a leaf are conjugate by the holonomy
of a path joining them. Taking `f` the identity of `x` shows that the holonomy groups of one leaf
at one point, on two transversals, are conjugate by the holonomy germ of the constant path, the
plaque projection from one transversal to the other
(`TauCeti.Foliation.holonomyGerm_const_eq_of_snd_eq`). Like `TauCeti.Isotropy.conj`, conjugation
is functorial in the arrow (`TauCeti.Foliation.HolonomyGroupoid.holonomyGroupConj_id`,
`TauCeti.Foliation.HolonomyGroupoid.holonomyGroupConj_comp` and
`TauCeti.Foliation.HolonomyGroupoid.holonomyGroupConj_symm`).

A foliation with a global foliation chart has trivial holonomy groups
(`TauCeti.Foliation.holonomyGroup_eq_bot_of_isFoliationChart_source_eq_univ`).

## Main definitions

* `TauCeti.Foliation.holonomyGroup F hι hz`: the holonomy group at `z` on the transversal `ι`.
* `TauCeti.Foliation.HolonomyGroupoid.holonomyHom`: the holonomy germs of the isotropy arrows of
  the holonomy groupoid, as a group homomorphism.
* `TauCeti.Foliation.HolonomyGroupoid.isotropyMulEquivHolonomyGroup`: the isotropy group of the
  holonomy groupoid is the holonomy group.
* `TauCeti.Foliation.HolonomyGroupoid.holonomyGroupConj`: conjugation of holonomy groups along an
  arrow of the holonomy groupoid.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2 and §3.1;
  arXiv:math/0504095v2, pp. 9 and 23.
-/

public section

open CategoryTheory Filter Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ∞ω}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}
  {G₀ H₀ N₀ G₁ H₁ N₁ G₂ H₂ N₂ : Type*}
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [TopologicalSpace H₀]
  {J₀ : ModelWithCorners ℝ G₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold J₀ 1 N₀]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ G₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ 1 N₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [TopologicalSpace H₂]
  {J₂ : ModelWithCorners ℝ G₂ H₂} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold J₂ 1 N₂]
  {ι₀ : N₀ → M} {ι₁ : N₁ → M} {ι₂ : N₂ → M} {z₀ : N₀} {z₁ : N₁} {z₂ : N₂}

/-! ### The holonomy group -/

variable (F) in
/-- The **holonomy group** of the leaf of `F` through `ι₀ z₀`, at that point, on a `C¹`
transversal `ι₀` based at an interior point `z₀`: the holonomy germs at `z₀`, from `ι₀` to itself,
of the leafwise loops at `ι₀ z₀` (`TauCeti.Foliation.mem_holonomyGroup_iff`). It is a subgroup of
the invertible germs at `z₀` of self-maps of the transversal; the product `u * v` is the composite
germ `u ∘ v`, the holonomy germ of the loop running through the loop of `v` first.

Kordyukov defines the holonomy group as the image of the fundamental group of the leaf, with its
leaf topology, under the holonomy homomorphism. Here it is defined through leafwise loops, the
`C¹` loops tangent to the foliation, whose holonomy germs are defined directly. The two agree
because every loop in a leaf is homotopic in the leaf to a leafwise loop; that comparison is not
made here. -/
def holonomyGroup (hι₀ : F.IsTransversal J₀ 1 ι₀) (hz₀ : J₀.IsInteriorPoint z₀) :
    Subgroup (Germ.End (𝓝 z₀))ˣ where
  carrier := {u | ∃ γ : ℝ → M, F.IsLeafwisePath γ ∧ γ 0 = ι₀ z₀ ∧ γ 1 = ι₀ z₀ ∧
    F.holonomyGerm ι₀ ι₀ γ z₀ z₀ = (u : Germ.End (𝓝 z₀)).germ}
  one_mem' := ⟨fun _ ↦ ι₀ z₀, isLeafwisePath_const F _, rfl, rfl, by
    rw [Units.val_one, Germ.End.germ_one]
    exact holonomyGerm_const F.one_le hι₀ one_ne_zero z₀⟩
  mul_mem' := by
    rintro u v ⟨γ, hγ, hγ₀, hγ₁, hu⟩ ⟨δ, hδ, hδ₀, hδ₁, hv⟩
    have hu' : (⟨_, tendsto_holonomyGerm hι₀.isSmoothEmbedding.isEmbedding.isInducing⟩ :
        Germ.End (𝓝 z₀)) = u := Germ.End.ext hu
    have hv' : (⟨_, tendsto_holonomyGerm hι₀.isSmoothEmbedding.isEmbedding.isInducing⟩ :
        Germ.End (𝓝 z₀)) = v := Germ.End.ext hv
    refine ⟨curveConcatIcc δ γ, hδ.curveConcatIcc hγ (hδ₁.trans hγ₀.symm),
      curveConcatIcc_zero.trans hδ₀, curveConcatIcc_one.trans hγ₁, ?_⟩
    rw [Units.val_mul, ← hu', ← hv', Germ.End.germ_mul]
    exact holonomyGerm_curveConcatIcc F.one_le hδ hγ
      (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hδ₀ hι₀ hδ₁ hz₀ hι₀ hγ₀ hγ₁ hz₀
  inv_mem' := by
    rintro u ⟨γ, hγ, hγ₀, hγ₁, hu⟩
    have hu' : (⟨_, tendsto_holonomyGerm hι₀.isSmoothEmbedding.isEmbedding.isInducing⟩ :
        Germ.End (𝓝 z₀)) = u := Germ.End.ext hu
    refine ⟨fun t ↦ γ (1 - t), hγ.reverse, by simp only [sub_zero, hγ₁],
      by simp only [sub_self, hγ₀], ?_⟩
    -- The holonomy germ of the reversed loop is a left inverse of `u`, hence equals `u⁻¹`.
    refine Germ.eq_of_compTendsto'_eq_id (u : Germ.End (𝓝 z₀)).tendsto
      (↑u⁻¹ : Germ.End (𝓝 z₀)).tendsto ?_ ?_
    · rw [← hu']
      exact holonomyGerm_reverse_compTendsto'_holonomyGerm F.one_le hγ hι₀ hγ₀ hz₀ hι₀ hγ₁ hz₀
    · rw [← Germ.End.germ_mul, Units.mul_inv, Germ.End.germ_one]

/-- An invertible germ lies in the holonomy group exactly when it is the holonomy germ of a leafwise
loop at `ι₀ z₀`. -/
@[simp]
theorem mem_holonomyGroup_iff {hι₀ : F.IsTransversal J₀ 1 ι₀} {hz₀ : J₀.IsInteriorPoint z₀}
    {u : (Germ.End (𝓝 z₀))ˣ} :
    u ∈ F.holonomyGroup hι₀ hz₀ ↔ ∃ γ : ℝ → M, F.IsLeafwisePath γ ∧ γ 0 = ι₀ z₀ ∧
      γ 1 = ι₀ z₀ ∧ F.holonomyGerm ι₀ ι₀ γ z₀ z₀ = (u : Germ.End (𝓝 z₀)).germ :=
  Iff.rfl

/-! ### The holonomy group is the isotropy group of the holonomy groupoid -/

namespace HolonomyGroupoid

variable {x y : F.HolonomyGroupoid}

/-- The **holonomy homomorphism** of the isotropy group of the holonomy groupoid at `x`, on a `C¹`
transversal `ι₀` with `x.as = ι₀ z₀` based at an interior point `z₀`: an isotropy arrow is sent to
its holonomy germ at `z₀`, from `ι₀` to itself. The isotropy product `g * h = h ≫ g` goes to the
composite germ `hol(g) ∘ hol(h)`. It is injective
(`TauCeti.Foliation.HolonomyGroupoid.holonomyHom_injective`) with range the holonomy group
(`TauCeti.Foliation.HolonomyGroupoid.range_holonomyHom`). -/
noncomputable def holonomyHom (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀)
    (hz₀ : J₀.IsInteriorPoint z₀) : Isotropy F.HolonomyGroupoid x →* (Germ.End (𝓝 z₀))ˣ :=
  MonoidHom.toHomUnits
    { toFun g := ⟨holonomyGerm (Isotropy.mulEquivAut x g).asIso.hom
          (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hx hι₀ hx hz₀,
        tendsto_holonomyGerm _ _ _ _ _ _⟩
      map_one' := Germ.End.ext <| by
        simp only [map_one, Aut.one_asIso, Iso.refl_hom, holonomyGerm_id, Germ.End.germ_one]
      map_mul' g h := Germ.End.ext <| by
        simp only [map_mul, Aut.mul_asIso, Iso.trans_hom, Germ.End.germ_mul]
        exact holonomyGerm_comp _ _ _ hx hι₀ hx hz₀ hι₀ hx hz₀ }

/-- The holonomy homomorphism sends the isotropy arrow `f : x ⟶ x` to its holonomy germ. -/
@[simp]
theorem germ_holonomyHom_mk (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀)
    (hz₀ : J₀.IsInteriorPoint z₀) (f : x ⟶ x) :
    (holonomyHom hι₀ hx hz₀ ⟨⟨x, x, f⟩, rfl, rfl⟩ : Germ.End (𝓝 z₀)).germ =
      holonomyGerm f (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hx hι₀ hx hz₀ := by
  simp [holonomyHom]

/-- The holonomy homomorphism is injective: holonomy germs separate the isotropy arrows of the
holonomy groupoid. -/
theorem holonomyHom_injective (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀)
    (hz₀ : J₀.IsInteriorPoint z₀) : Function.Injective (holonomyHom hι₀ hx hz₀) := by
  intro g h hgh
  induction g using Isotropy.induction_on with | hom f => ?_
  induction h using Isotropy.induction_on with | hom f' => ?_
  have hgerm := congrArg (fun u : (Germ.End (𝓝 z₀))ˣ ↦ (u : Germ.End (𝓝 z₀)).germ) hgh
  simp only [germ_holonomyHom_mk] at hgerm
  rw [(holonomyGerm_inj hι₀ hz₀ hx hι₀ hx hz₀).1 hgerm]

/-- **The holonomy group is the image of the isotropy group.** The range of the holonomy
homomorphism at `x` is the holonomy group at `z₀`. -/
theorem range_holonomyHom (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀)
    (hz₀ : J₀.IsInteriorPoint z₀) :
    (holonomyHom hι₀ hx hz₀).range = F.holonomyGroup hι₀ hz₀ := by
  ext u
  rw [MonoidHom.mem_range, mem_holonomyGroup_iff]
  constructor
  · rintro ⟨g, rfl⟩
    induction g using Isotropy.induction_on with | hom f => ?_
    refine hom_induction_on f fun γ hγ h₀ h₁ ↦ ?_
    exact ⟨γ, hγ, h₀.trans hx, h₁.trans hx, by rw [germ_holonomyHom_mk, holonomyGerm_homMk]⟩
  · rintro ⟨γ, hγ, h₀, h₁, hu⟩
    refine ⟨⟨⟨x, x, homMk γ hγ (h₀.trans hx.symm) (h₁.trans hx.symm)⟩, rfl, rfl⟩,
      Units.ext (Germ.End.ext ?_)⟩
    rw [germ_holonomyHom_mk, holonomyGerm_homMk, hu]

/-- **The isotropy group of the holonomy groupoid is the holonomy group.** At an object `x` with
`x.as = ι₀ z₀`, for a `C¹` transversal `ι₀` based at an interior point `z₀`, the isotropy group of
the holonomy groupoid, with the product `g * h = h ≫ g`, is isomorphic to the holonomy group at
`z₀` by taking holonomy germs. -/
noncomputable def isotropyMulEquivHolonomyGroup (hι₀ : F.IsTransversal J₀ 1 ι₀)
    (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀) :
    Isotropy F.HolonomyGroupoid x ≃* F.holonomyGroup hι₀ hz₀ :=
  (MonoidHom.ofInjective (holonomyHom_injective hι₀ hx hz₀)).trans
    (MulEquiv.subgroupCongr (range_holonomyHom hι₀ hx hz₀))

/-- The isomorphism of the isotropy group with the holonomy group is the holonomy homomorphism. -/
@[simp]
theorem coe_isotropyMulEquivHolonomyGroup_apply (hι₀ : F.IsTransversal J₀ 1 ι₀)
    (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀) (g : Isotropy F.HolonomyGroupoid x) :
    (isotropyMulEquivHolonomyGroup hι₀ hx hz₀ g : (Germ.End (𝓝 z₀))ˣ) =
      holonomyHom hι₀ hx hz₀ g :=
  (rfl)

/-! ### Conjugation of holonomy groups -/

/-- **Conjugation of holonomy groups along an arrow.** An arrow `f : x ⟶ y` of the holonomy
groupoid, between points `x.as = ι₀ z₀` and `y.as = ι₁ z₁` of `C¹` transversals based at interior
points, carries the holonomy group at `z₀` isomorphically onto the holonomy group at `z₁`. It sends
`u` to the germ `u'` with `u' ∘ hol(f) = hol(f) ∘ u`
(`TauCeti.Foliation.HolonomyGroupoid.germ_holonomyGroupConj_compTendsto'`); it is conjugation of
isotropy groups along `f`, `TauCeti.Isotropy.conj`, read through
`TauCeti.Foliation.HolonomyGroupoid.isotropyMulEquivHolonomyGroup`. -/
noncomputable def holonomyGroupConj (f : x ⟶ y) (hι₀ : F.IsTransversal J₀ 1 ι₀)
    (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁)
    (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    F.holonomyGroup hι₀ hz₀ ≃* F.holonomyGroup hι₁ hz₁ :=
  ((isotropyMulEquivHolonomyGroup hι₀ hx hz₀).symm.trans (Isotropy.conj f)).trans
    (isotropyMulEquivHolonomyGroup hι₁ hy hz₁)

/-- **Holonomy groups along an arrow are conjugate by its holonomy germ.** For an arrow
`f : x ⟶ y` of the holonomy groupoid, between points `x.as = ι₀ z₀` and `y.as = ι₁ z₁` of `C¹`
transversals based at interior points, the image `u'` of an element `u` of the holonomy group at
`z₀` under `TauCeti.Foliation.HolonomyGroupoid.holonomyGroupConj` satisfies
`u' ∘ hol(f) = hol(f) ∘ u`, where `hol(f)` is the holonomy germ of `f` from `ι₀` to `ι₁`. -/
theorem germ_holonomyGroupConj_compTendsto' (f : x ⟶ y) (hι₀ : F.IsTransversal J₀ 1 ι₀)
    (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀) (hι₁ : F.IsTransversal J₁ 1 ι₁)
    (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) (u : F.holonomyGroup hι₀ hz₀) :
    ((holonomyGroupConj f hι₀ hx hz₀ hι₁ hy hz₁ u : (Germ.End (𝓝 z₁))ˣ) :
        Germ.End (𝓝 z₁)).germ.compTendsto'
        (holonomyGerm f (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hx hι₁ hy hz₁)
        (tendsto_holonomyGerm _ _ _ _ _ _) =
      (holonomyGerm f (Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt) hx hι₁ hy
        hz₁).compTendsto' ((u : (Germ.End (𝓝 z₀))ˣ) : Germ.End (𝓝 z₀)).germ
        ((u : (Germ.End (𝓝 z₀))ˣ) : Germ.End (𝓝 z₀)).tendsto := by
  have hc₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z :=
    Eventually.of_forall fun _ ↦ hι₀.continuous.continuousAt
  have hc₁ : ∀ᶠ z in 𝓝 z₁, ContinuousAt ι₁ z :=
    Eventually.of_forall fun _ ↦ hι₁.continuous.continuousAt
  obtain ⟨g, rfl⟩ := (isotropyMulEquivHolonomyGroup hι₀ hx hz₀).surjective u
  induction g using Isotropy.induction_on with | hom h => ?_
  simp only [holonomyGroupConj, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, Isotropy.conj_mk,
    coe_isotropyMulEquivHolonomyGroup_apply, germ_holonomyHom_mk]
  rw [holonomyGerm_comp (inv f) (h ≫ f) hc₁ hy hι₀ hx hz₀ hι₁ hy hz₁, Germ.compTendsto'_assoc,
    Germ.compTendsto'_congr_right _
      (holonomyGerm_inv_compTendsto'_holonomyGerm f hι₀ hx hz₀ hι₁ hy hz₁), Germ.compTendsto'_id,
    holonomyGerm_comp h f hc₀ hx hι₀ hx hz₀ hι₁ hy hz₁]

/-- Conjugation of holonomy groups along `f` is conjugation of isotropy groups along `f`,
`TauCeti.Isotropy.conj`, read through
`TauCeti.Foliation.HolonomyGroupoid.isotropyMulEquivHolonomyGroup`. -/
@[simp]
theorem holonomyGroupConj_isotropyMulEquivHolonomyGroup (f : x ⟶ y)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁)
    (g : Isotropy F.HolonomyGroupoid x) :
    holonomyGroupConj f hι₀ hx hz₀ hι₁ hy hz₁ (isotropyMulEquivHolonomyGroup hι₀ hx hz₀ g) =
      isotropyMulEquivHolonomyGroup hι₁ hy hz₁ (Isotropy.conj f g) := by
  rw [holonomyGroupConj, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- Conjugation of holonomy groups along an identity arrow, on one transversal, is the identity. -/
@[simp]
theorem holonomyGroupConj_id (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀)
    (hz₀ : J₀.IsInteriorPoint z₀) :
    holonomyGroupConj (𝟙 x) hι₀ hx hz₀ hι₀ hx hz₀ = MulEquiv.refl (F.holonomyGroup hι₀ hz₀) :=
  MulEquiv.ext fun u ↦ by
    rw [holonomyGroupConj, Isotropy.conj_id, MulEquiv.trans_apply, MulEquiv.trans_apply,
      MulEquiv.refl_apply, MulEquiv.apply_symm_apply, MulEquiv.refl_apply]

/-- Conjugation of holonomy groups along a composite is the composite of the conjugations, through
any transversal at the intermediate point. -/
theorem holonomyGroupConj_comp {w : F.HolonomyGroupoid} (f : x ⟶ y) (g : y ⟶ w)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁)
    (hι₂ : F.IsTransversal J₂ 1 ι₂) (hw : w.as = ι₂ z₂) (hz₂ : J₂.IsInteriorPoint z₂) :
    holonomyGroupConj (f ≫ g) hι₀ hx hz₀ hι₂ hw hz₂ =
      (holonomyGroupConj f hι₀ hx hz₀ hι₁ hy hz₁).trans
        (holonomyGroupConj g hι₁ hy hz₁ hι₂ hw hz₂) :=
  MulEquiv.ext fun u ↦ by
    obtain ⟨k, rfl⟩ := (isotropyMulEquivHolonomyGroup hι₀ hx hz₀).surjective u
    rw [MulEquiv.trans_apply, holonomyGroupConj_isotropyMulEquivHolonomyGroup,
      holonomyGroupConj_isotropyMulEquivHolonomyGroup,
      holonomyGroupConj_isotropyMulEquivHolonomyGroup, Isotropy.conj_comp, MulEquiv.trans_apply]

/-- Conjugation of holonomy groups along `f` is inverse to conjugation along `inv f`. -/
@[simp]
theorem holonomyGroupConj_symm (f : x ⟶ y)
    (hι₀ : F.IsTransversal J₀ 1 ι₀) (hx : x.as = ι₀ z₀) (hz₀ : J₀.IsInteriorPoint z₀)
    (hι₁ : F.IsTransversal J₁ 1 ι₁) (hy : y.as = ι₁ z₁) (hz₁ : J₁.IsInteriorPoint z₁) :
    (holonomyGroupConj f hι₀ hx hz₀ hι₁ hy hz₁).symm =
      holonomyGroupConj (inv f) hι₁ hy hz₁ hι₀ hx hz₀ :=
  MulEquiv.ext fun u ↦ by
    obtain ⟨k, rfl⟩ := (isotropyMulEquivHolonomyGroup hι₁ hy hz₁).surjective u
    rw [MulEquiv.symm_apply_eq, holonomyGroupConj_isotropyMulEquivHolonomyGroup,
      holonomyGroupConj_isotropyMulEquivHolonomyGroup, ← Isotropy.conj_symm,
      MulEquiv.apply_symm_apply]

end HolonomyGroupoid

/-! ### Trivial holonomy -/

/-- **Global foliation charts give trivial holonomy groups.** If `F` admits a `C^m` foliation chart
(`m ≠ 0`) whose domain is the whole manifold, then every holonomy group of `F` is trivial. -/
theorem holonomyGroup_eq_bot_of_isFoliationChart_source_eq_univ
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω}
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    (hsrc : φ.source = univ) (hι₀ : F.IsTransversal J₀ 1 ι₀) (hz₀ : J₀.IsInteriorPoint z₀) :
    F.holonomyGroup hι₀ hz₀ = ⊥ := by
  let x : F.HolonomyGroupoid := ⟨ι₀ z₀⟩
  have := HolonomyGroupoid.subsingleton_hom_of_isFoliationChart_source_eq_univ hφ hm hsrc x x
  rw [← HolonomyGroupoid.range_holonomyHom hι₀ (x := x) rfl hz₀, MonoidHom.range_eq_bot_iff]
  ext g : 1
  induction g using Isotropy.induction_on with | hom h => ?_
  rw [Subsingleton.elim h (𝟙 x), one_apply]
  exact Units.ext (Germ.End.ext (by
    rw [HolonomyGroupoid.germ_holonomyHom_mk, HolonomyGroupoid.holonomyGerm_id, Units.val_one,
      Germ.End.germ_one]))

end TauCeti.Foliation
