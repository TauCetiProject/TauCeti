/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sheaves.LocallySurjective
public import TauCeti.Geometry.Manifold.Instances.AddCircle

/-!
# The smooth exponential sequence of a manifold

Let `M` be a smooth manifold and `p > 0`. Composing with the quotient map `ℝ → ℝ / pℤ`, an
additive Lie group homomorphism, is a morphism of sheaves of abelian groups

`TauCeti.smoothSheafAddCommGroup.coeAddCircle : C^∞(-, ℝ) ⟶ C^∞(-, ℝ / pℤ)`

from the sheaf of smooth real functions on `M` to the sheaf of smooth functions with values in the
circle `AddCircle p`. For `p = 1`, and with `ℝ / ℤ` identified with the unit circle by
`t ↦ exp(2πit)`, this is the exponential map of the *smooth exponential sequence*

`0 ⟶ ℤ ⟶ C^∞(-, ℝ) ⟶ C^∞(-, ℝ / ℤ) ⟶ 0`

whose connecting maps produce the first Chern class of circle bundles. This file proves the two
facts behind its exactness.

* The morphism is **locally surjective**
  (`TauCeti.smoothSheafAddCommGroup.isLocallySurjective_coeAddCircle`): near each point, a smooth
  circle-valued function is the class of a smooth real function, its local logarithm. Indeed every
  extended chart of `AddCircle p` is a smooth local lift through the quotient map
  (`AddCircle.exists_contMDiffOn_coe_comp_eq`). Equivalently, the morphism is surjective on every
  stalk (`TauCeti.smoothSheafAddCommGroup.surjective_stalkFunctor_map_coeAddCircle`). Only this
  local statement is claimed: lifts on overlapping open sets may differ by elements of `pℤ`, and
  these differences are what the connecting maps of the sequence record.
* Its **kernel** consists of `p` times the locally constant integer-valued functions
  (`TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_eq_zero_iff`): a smooth real function whose
  class vanishes is continuous with values in the discrete subgroup `pℤ`, hence locally constant.
  The same holds for germs at a point
  (`TauCeti.smoothSheafAddCommGroup.stalkFunctor_map_coeAddCircle_eq_zero_iff`), which is the
  exactness of the sequence on stalks at `C^∞(-, ℝ)`.

The locally constant integer sheaf itself, as an object identified with this kernel, and the
comparison with Mathlib's multiplicative sheaf `smoothSheafCommGroup` of `Circle`-valued functions
are not constructed here.

## Main definitions

* `TauCeti.smoothSheafAddCommGroup.coeAddCircle`: the morphism of sheaves
  `C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p)` given by the quotient map.

## Main results

* `AddCircle.exists_contMDiffOn_coe_comp_eq`: a smooth map into `AddCircle p` has a smooth local
  lift to `ℝ` near each point.
* `TauCeti.smoothSheafAddCommGroup.isLocallySurjective_coeAddCircle` and
  `TauCeti.smoothSheafAddCommGroup.surjective_stalkFunctor_map_coeAddCircle`: the quotient map is
  locally surjective, and surjective on stalks.
* `TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_eq_zero_iff_forall_mem_zmultiples` and
  `TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_eq_zero_iff`: a section lies in the kernel
  exactly when its values lie in `pℤ`, exactly when it is `p` times a locally constant
  integer-valued function.
* `TauCeti.smoothSheafAddCommGroup.stalkFunctor_map_coeAddCircle_eq_zero_iff`: a germ lies in the
  kernel of the stalk map exactly when it is the germ of such a function.

## References

* Liviu I. Nicolaescu, *Lectures on the Geometry of Manifolds*, third edition, World Scientific,
  2021, Remark 8.2.2 (the smooth exponential sequence).
* Raoul Bott, Loring W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §6 (the first Chern class through the exponential sequence).
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace AddCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {p : ℝ} [Fact (0 < p)]

/-- **Smooth local lifts to `ℝ`.** A `C^n` map `g` into `AddCircle p` is, near each point `x`, the
class of a `C^n` real function: on the open neighbourhood `g ⁻¹' (chartAt ℝ (g x)).source` of `x`,
the function `extChartAt 𝓘(ℝ) (g x) ∘ g` is `C^n` and represents `g`. -/
theorem exists_contMDiffOn_coe_comp_eq {n : ℕ∞ω} {g : N → AddCircle p} (hg : ContMDiff I 𝓘(ℝ) n g)
    (x : N) : ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ ∃ f : N → ℝ, ContMDiffOn I 𝓘(ℝ) n f W ∧
      ∀ y ∈ W, (f y : AddCircle p) = g y := by
  refine ⟨g ⁻¹' (chartAt ℝ (g x)).source,
    (chartAt ℝ (g x)).open_source.preimage hg.continuous, mem_chart_source ℝ (g x),
    extChartAt 𝓘(ℝ) (g x) ∘ g, ?_, fun y hy ↦ coe_extChartAt_apply (g x) (by simpa using hy)⟩
  exact (contMDiffOn_extChartAt (n := n)).comp hg.contMDiffOn fun y hy ↦ hy

end AddCircle

namespace TauCeti.smoothSheafAddCommGroup

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) (M : Type) [TopologicalSpace M]
  [ChartedSpace HM M] (p : ℝ) [Fact (0 < p)]

/-- The morphism `C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p)` of sheaves of abelian groups on `M` sending a
smooth real function to its class modulo `pℤ`. For `p = 1`, after identifying `ℝ / ℤ` with the
unit circle by `t ↦ exp(2πit)`, it is the exponential map `f ↦ exp(2πif)` of the smooth
exponential sequence. -/
def coeAddCircle :
    smoothSheafAddCommGroup IM 𝓘(ℝ) M ℝ ⟶ smoothSheafAddCommGroup IM 𝓘(ℝ) M (AddCircle p) :=
  smoothSheafAddCommGroup.compLeft IM 𝓘(ℝ) 𝓘(ℝ) M ℝ (AddCircle p)
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples p)) (AddCircle.contMDiff_coe p ∞)

variable {IM M p}

/-- The morphism `coeAddCircle` sends a smooth real function on an open set to its class
modulo `pℤ`, pointwise. -/
@[simp]
theorem coeAddCircle_app_apply {U : Opens (TopCat.of M)} (f : C^∞⟮IM, U; 𝓘(ℝ), ℝ⟯) (x : U) :
    @DFunLike.coe (no_index C^∞⟮IM, U; 𝓘(ℝ), AddCircle p⟯) (no_index ↥U) (fun _ ↦ AddCircle p) _
        (no_index ((coeAddCircle IM M p).hom.app (op U) f)) x = (f x : AddCircle p) :=
  (rfl)

/-- **Smooth circle-valued functions have local logarithms.** The morphism
`C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p)` is locally surjective: near each point of its domain, a smooth
function with values in `AddCircle p` is the class of a smooth real function. -/
theorem isLocallySurjective_coeAddCircle :
    TopCat.Presheaf.IsLocallySurjective (coeAddCircle IM M p).hom := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  -- Lift `t` through an extended chart of `AddCircle p` on an open subset `W` of `U` around `x`.
  obtain ⟨W, hW, hxW, f, hf, hft⟩ :=
    AddCircle.exists_contMDiffOn_coe_comp_eq (smoothSheaf.contMDiff_section t) ⟨x, hx⟩
  let V : Opens (TopCat.of M) := ⟨Subtype.val '' W, U.isOpen.isOpenMap_subtypeVal W hW⟩
  have hVU : V ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have hmem (y : V) : Opens.inclusion hVU y ∈ W := by
    obtain ⟨z, hz, hzy⟩ := y.property
    have hyz : Opens.inclusion hVU y = z := Subtype.ext hzy.symm
    rwa [hyz]
  refine ⟨V, hVU, ⟨⟨f ∘ Opens.inclusion hVU, hf.comp_contMDiff (contMDiff_inclusion hVU) hmem⟩,
    ContMDiffMap.ext fun y ↦ hft _ (hmem y)⟩, ⟨x, hx⟩, hxW, rfl⟩

/-- **The exponential map is surjective on stalks.** Every germ of a smooth `AddCircle p`-valued
function at a point is the class of a germ of a smooth real function. -/
theorem surjective_stalkFunctor_map_coeAddCircle (x : M) :
    Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of M) x).map
        (coeAddCircle IM M p).hom) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1
    isLocallySurjective_coeAddCircle x

/-- A smooth real function on an open set has zero class in `AddCircle p` exactly when all its
values lie in `pℤ`. -/
theorem coeAddCircle_app_eq_zero_iff_forall_mem_zmultiples {U : Opens (TopCat.of M)}
    (f : C^∞⟮IM, U; 𝓘(ℝ), ℝ⟯) :
    (coeAddCircle IM M p).hom.app (op U) f = 0 ↔ ∀ x, f x ∈ AddSubgroup.zmultiples p := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · rw [AddSubgroup.mem_zmultiples_iff, ← AddCircle.coe_eq_zero_iff p]
    exact (coeAddCircle_app_apply f x).symm.trans
      (congrArg (fun g : C^∞⟮IM, U; 𝓘(ℝ), AddCircle p⟯ ↦ g x) h)
  · exact (coeAddCircle_app_apply f x).trans
      ((AddCircle.coe_eq_zero_iff p).2 (AddSubgroup.mem_zmultiples_iff.1 (h x)))

/-- **The kernel of the exponential map.** A smooth real function on an open set has zero class in
`AddCircle p` exactly when it is `p` times a locally constant integer-valued function. -/
theorem coeAddCircle_app_eq_zero_iff {U : Opens (TopCat.of M)} (f : C^∞⟮IM, U; 𝓘(ℝ), ℝ⟯) :
    (coeAddCircle IM M p).hom.app (op U) f = 0 ↔
      ∃ n : U → ℤ, IsLocallyConstant n ∧ ∀ x, f x = n x • p := by
  rw [coeAddCircle_app_eq_zero_iff_forall_mem_zmultiples]
  refine ⟨fun h ↦ ?_, fun ⟨n, _, hn⟩ x ↦ hn x ▸ AddSubgroup.zsmul_mem_zmultiples p (n x)⟩
  -- `f` is continuous with values in the discrete subgroup `pℤ`, hence locally constant there.
  let g : U → AddSubgroup.zmultiples p := fun x ↦ ⟨f x, h x⟩
  have hg : IsLocallyConstant g := (IsLocallyConstant.iff_continuous g).2
    (f.contMDiff.continuous.subtype_mk h)
  let e : AddSubgroup.zmultiples p → ℤ := fun y ↦
    (AddSubgroup.mem_zmultiples_iff.1 y.property).choose
  exact ⟨e ∘ g, hg.comp e, fun x ↦
    (AddSubgroup.mem_zmultiples_iff.1 (g x).property).choose_spec.symm⟩

/-- **Exactness of the exponential sequence on stalks of `C^∞(-, ℝ)`.** The class in `AddCircle p`
of a germ at `x` of a smooth real function vanishes exactly when the germ is that of `p` times a
locally constant integer-valued function. -/
theorem stalkFunctor_map_coeAddCircle_eq_zero_iff (x : M)
    (s : ToType
      (TopCat.Presheaf.stalk (smoothSheafAddCommGroup IM 𝓘(ℝ) M ℝ).obj (x : TopCat.of M))) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of M) x).map
        (coeAddCircle IM M p).hom s = 0 ↔
      ∃ (U : Opens (TopCat.of M)) (hx : x ∈ U) (f : C^∞⟮IM, U; 𝓘(ℝ), ℝ⟯),
        TopCat.Presheaf.germ (smoothSheafAddCommGroup IM 𝓘(ℝ) M ℝ).obj U x hx f = s ∧
          ∃ n : U → ℤ, IsLocallyConstant n ∧ ∀ y, f y = n y • p := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hxU, f, hfs, hf⟩ ↦ ?_⟩
  · obtain ⟨U, hxU, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ s
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
    -- The class of `f` vanishes on a neighbourhood `W` of `x`, where the kernel is known.
    obtain ⟨W, hxW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq
      (smoothSheafAddCommGroup IM 𝓘(ℝ) M (AddCircle p)).obj x hxU hxU
      ((coeAddCircle IM M p).hom.app (op U) f) 0 (h.trans (map_zero (ConcreteCategory.hom
        (TopCat.Presheaf.germ (smoothSheafAddCommGroup IM 𝓘(ℝ) M (AddCircle p)).obj U x hxU))).symm)
    rw [map_zero, ← NatTrans.naturality_apply] at hW
    exact ⟨W, hxW, (smoothSheafAddCommGroup IM 𝓘(ℝ) M ℝ).obj.map iU.op f,
      TopCat.Presheaf.germ_res_apply _ iU x hxW f, (coeAddCircle_app_eq_zero_iff _).1 hW⟩
  · subst hfs
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (coeAddCircle IM M p).hom
      f).trans ?_
    rw [(coeAddCircle_app_eq_zero_iff f).2 hf]
    exact map_zero _

end TauCeti.smoothSheafAddCommGroup
