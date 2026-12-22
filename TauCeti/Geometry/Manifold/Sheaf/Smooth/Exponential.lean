/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sheaves.LocallySurjective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Cohomology
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Pullback
public import TauCeti.Topology.Sheaves.Exact
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.AddCircle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.Topology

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
  stalk (`TauCeti.smoothSheafAddCommGroup.stalkFunctor_map_coeAddCircle_surjective`). Only this
  local statement is claimed: lifts on overlapping open sets may differ by elements of `pℤ`, and
  these differences are what the connecting maps of the sequence record. Over a simply connected
  open set the lift is global (`TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_surjective`), by
  the lifting criterion for the covering map `ℝ → AddCircle p`, a smooth local diffeomorphism
  (`IsCoveringMap.exists_contMDiff_lift`); over the circle itself, the identity function has no
  smooth logarithm.
* Its **kernel** consists of `p` times the locally constant integer-valued functions
  (`TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_eq_zero_iff`): a smooth real function whose
  class vanishes is continuous with values in the discrete subgroup `pℤ`, hence locally constant.
  The same holds for germs at a point
  (`TauCeti.smoothSheafAddCommGroup.stalkFunctor_map_coeAddCircle_eq_zero_iff`), which is the
  exactness of the sequence on stalks at `C^∞(-, ℝ)`.

**The short exact sequence.** The kernel is the sheaf `ℤ_M` of locally constant integer-valued
functions (`TopCat.locallyConstantAddCommGrpSheaf`), included by `n ↦ n • p`
(`TauCeti.smoothSheafAddCommGroup.ofLocallyConstant`). So

`0 ⟶ ℤ_M ⟶ C^∞(-, ℝ) ⟶ C^∞(-, ℝ / pℤ) ⟶ 0`

is a short exact sequence of sheaves of abelian groups
(`TauCeti.smoothSheafAddCommGroup.exponentialShortComplex_shortExact`): the inclusion is a
monomorphism because `p ≠ 0`, the sequence of sections is exact over every open set by the
description of the kernel, and the quotient map is an epimorphism because it is locally
surjective.

**The connecting maps.** On a Hausdorff, `σ`-compact finite-dimensional manifold the sheaf
`C^∞(-, ℝ)` is acyclic (`TauCeti.smoothSheafAddCommGroup.subsingleton_H_of_pos`), so the long exact
sequence of sheaf cohomology (`CategoryTheory.Sheaf.H.δ`) shows that the connecting map

`δ : Hⁿ(M; C^∞(-, ℝ / pℤ)) ⟶ Hⁿ⁺¹(M; ℤ_M)`

is surjective in every degree
(`TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_surjective`) and bijective for
`n ≥ 1` (`TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_bijective`,
`TauCeti.smoothSheafAddCommGroup.exponentialδAddEquiv`). In degree one this identifies the group
`H¹(M; C^∞(-, ℝ / ℤ))`, which classifies smooth principal circle bundles through their transition
functions, with `H²(M; ℤ_M)`, the isomorphism through which the first Chern class of a circle
bundle is read off its transition functions. In
degree zero, every class of `H¹(M; ℤ_M)` is the image of a smooth global function with values in
the circle.

The comparison of `ℤ_M` with Mathlib's sheafified constant sheaf `constantSheaf` is not
constructed here. The comparison of `C^∞(-, AddCircle p)` with Mathlib's multiplicative sheaf
`smoothSheafCommGroup` of `Circle`-valued functions, and the exponential sequence with values in
`Circle`, are in `TauCeti.Geometry.Manifold.Sheaf.Smooth.Circle`.

## Main definitions

* `TauCeti.smoothSheafAddCommGroup.coeAddCircle`: the morphism of sheaves
  `C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p)` given by the quotient map.
* `TauCeti.smoothSheafAddCommGroup.ofLocallyConstant`: the morphism of sheaves
  `ℤ_M ⟶ C^∞(-, ℝ)`, `n ↦ n • p`.
* `TauCeti.smoothSheafAddCommGroup.exponentialShortComplex`: the smooth exponential sequence
  `ℤ_M ⟶ C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p)`.
* `TauCeti.smoothSheafAddCommGroup.exponentialδAddEquiv`: for `n ≥ 1`, the connecting isomorphism
  `Hⁿ(M; C^∞(-, AddCircle p)) ≃+ Hⁿ⁺¹(M; ℤ_M)`.

## Main results

* `TauCeti.smoothSheafAddCommGroup.isLocallySurjective_coeAddCircle` and
  `TauCeti.smoothSheafAddCommGroup.stalkFunctor_map_coeAddCircle_surjective`: the quotient map is
  locally surjective, and surjective on stalks.
* `TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_surjective`: over a simply connected open set
  the quotient map is surjective on sections.
* `TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_eq_zero_iff_forall_mem_zmultiples` and
  `TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_eq_zero_iff`: a section lies in the kernel
  exactly when its values lie in `pℤ`, exactly when it is `p` times a locally constant
  integer-valued function.
* `TauCeti.smoothSheafAddCommGroup.stalkFunctor_map_coeAddCircle_eq_zero_iff`: a germ lies in the
  kernel of the stalk map exactly when it is the germ of such a function.
* `TauCeti.smoothSheafAddCommGroup.exponentialShortComplex_shortExact`: the smooth exponential
  sequence is a short exact sequence of sheaves.
* `TauCeti.smoothSheafAddCommGroup.ofLocallyConstant_hom_comp_smoothSheafAddCommGroupHom`: the map
  `n ↦ n • p` commutes with pullback of functions along a smooth map.
* `TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_surjective`,
  `TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_injective` and
  `TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_bijective`: its connecting maps in
  sheaf cohomology are surjective in every degree, and injective and bijective in positive
  degrees.

## References

* Liviu I. Nicolaescu, *Lectures on the Geometry of Manifolds*, third edition, World Scientific,
  2021, Remark 8.2.2 (the smooth exponential sequence).
* Raoul Bott, Loring W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §6 (the first Chern class through the exponential sequence).
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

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

variable (IM M p) in
/-- The morphism `coeAddCircle` is postcomposition with the quotient map `ℝ → AddCircle p`. -/
theorem coeAddCircle_eq_compLeft :
    coeAddCircle IM M p = smoothSheafAddCommGroup.compLeft IM 𝓘(ℝ) 𝓘(ℝ) M ℝ (AddCircle p)
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples p)) (AddCircle.contMDiff_coe p ∞) := by
  ext U : 3
  exact AddCommGrpCat.ext fun f ↦ ContMDiffMap.ext fun x ↦ coeAddCircle_app_apply f x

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
theorem stalkFunctor_map_coeAddCircle_surjective (x : M) :
    Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of M) x).map
        (coeAddCircle IM M p).hom) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1
    isLocallySurjective_coeAddCircle x

/-- **Smooth logarithms over simply connected open sets.** Over a simply connected open set `U`,
the morphism `C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p)` is surjective: every smooth function on `U` with
values in `AddCircle p` is the class of a smooth real function on `U`. -/
theorem coeAddCircle_app_surjective {U : Opens (TopCat.of M)} [SimplyConnectedSpace U] :
    Function.Surjective ((coeAddCircle IM M p).hom.app (op U)) := by
  intro g
  have := IM.locallyPathConnectedSpace_of_chartedSpace U
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U)
  -- Lift `g` through the covering map `ℝ → AddCircle p`, a smooth local diffeomorphism.
  have hlift {G : U → AddCircle p} (hG : ContMDiff IM 𝓘(ℝ) ∞ G) :
      ∃ f : U → ℝ, ContMDiff IM 𝓘(ℝ) ∞ f ∧ (↑) ∘ f = G := by
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (G x₀)
    obtain ⟨f, hf, hfG, -⟩ := (AddCircle.isCoveringMap_coe p).exists_contMDiff_lift
      (AddCircle.isLocalDiffeomorph_coe p ∞) hG x₀ ht₀
    exact ⟨f, hf, hfG⟩
  obtain ⟨f, hf, hfg⟩ := hlift (smoothSheaf.contMDiff_section g)
  exact ⟨⟨f, hf⟩, ContMDiffMap.ext fun x ↦ (coeAddCircle_app_apply _ x).trans (congrFun hfg x)⟩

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

/-! ### The short exact sequence -/

variable (IM M p)

omit [Fact (0 < p)] in
/-- The additive map `n ↦ n • p` from locally constant integer-valued functions on an open set `U`
to smooth real functions on `U`. -/
def ofLocallyConstantHom (U : Opens (TopCat.of M)) :
    LocallyConstant U ℤ →+ C^∞⟮IM, U; 𝓘(ℝ), ℝ⟯ where
  toFun n := ⟨fun x ↦ n x • p, (n.isLocallyConstant.comp (· • p)).contMDiff⟩
  map_zero' := ContMDiffMap.ext fun _ ↦ zero_smul ℤ p
  map_add' a b := ContMDiffMap.ext fun x ↦ add_smul (a x) (b x) p

omit [Fact (0 < p)] in
variable {IM M p} in
@[simp]
theorem ofLocallyConstantHom_apply_apply {U : Opens (TopCat.of M)} (n : LocallyConstant U ℤ)
    (x : U) : ofLocallyConstantHom IM M p U n x = n x • p :=
  (rfl)

omit [Fact (0 < p)] in
variable {p} in
/-- For `p ≠ 0` the map `n ↦ n • p` is injective. -/
theorem ofLocallyConstantHom_injective (hp : p ≠ 0) (U : Opens (TopCat.of M)) :
    Function.Injective (ofLocallyConstantHom IM M p U) := fun _ _ h ↦
  LocallyConstant.ext fun x ↦ smul_left_injective ℤ hp <|
    congrArg (fun f : C^∞⟮IM, U; 𝓘(ℝ), ℝ⟯ ↦ f x) h

omit [Fact (0 < p)] in
/-- The morphism `ℤ_M ⟶ C^∞(-, ℝ)` of sheaves of abelian groups on `M` sending a locally constant
integer-valued function `n` to the smooth real function `n • p`. Its image is the kernel of
`TauCeti.smoothSheafAddCommGroup.coeAddCircle`. -/
def ofLocallyConstant :
    TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ ⟶
      smoothSheafAddCommGroup IM 𝓘(ℝ) M ℝ where
  hom :=
    { app U := AddCommGrpCat.ofHom (ofLocallyConstantHom IM M p U.unop)
      naturality _ _ _ := by ext; rfl }

omit [Fact (0 < p)] in
variable {IM M p} in
/-- The morphism `ofLocallyConstant` sends a locally constant integer-valued function `n` to the
smooth real function `n • p`, pointwise. -/
@[simp]
theorem ofLocallyConstant_app_apply {U : Opens (TopCat.of M)} (n : LocallyConstant U ℤ) (x : U) :
    @DFunLike.coe (no_index C^∞⟮IM, U; 𝓘(ℝ), ℝ⟯) (no_index ↥U) (fun _ ↦ ℝ) _
        (no_index ((ofLocallyConstant IM M p).hom.app (op U) n)) x = n x • p :=
  (rfl)

section Pullback

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N]

omit [Fact (0 < p)] in
variable {IM M p} in
/-- **`n ↦ n • p` commutes with pullback.** For a smooth map `f : N → M`, pulling a locally
constant integer-valued function back along `f` and then mapping it to `n • p` is mapping it to
`n • p` and then pulling the smooth real function back along `f`. -/
theorem ofLocallyConstant_hom_comp_smoothSheafAddCommGroupHom {f : N → M}
    (hf : ContMDiff IN IM ∞ f) :
    (ofLocallyConstant IM M p).hom ≫ (hf.smoothSheafAddCommGroupHom IN IM 𝓘(ℝ) ℝ).hom =
      (TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap ℤ ≫
        (TopCat.Presheaf.pushforward AddCommGrpCat (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (ofLocallyConstant IN N p).hom := by
  refine NatTrans.ext <| funext fun U ↦ AddCommGrpCat.ext fun (n : LocallyConstant U.unop ℤ) ↦
    ContMDiffMap.ext fun x ↦ ?_
  -- `rw` cannot match the pointwise lemmas inside the composite components, whose types only
  -- agree up to unfolding, so both sides are evaluated by chaining the lemmas themselves.
  refine (((hf.smoothSheafAddCommGroupHom_hom_app_apply _ x).trans
    (ofLocallyConstant_app_apply _ _)).trans ?_).trans
      (ofLocallyConstant_app_apply (p := p) _ x).symm
  congr 1
  exact (LocallyConstant.congr_fun
    ((TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap_app_apply U n) x).symm

end Pullback

/-- The composite `ℤ_M ⟶ C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p)` vanishes: `n • p` has zero class
modulo `pℤ`. -/
theorem ofLocallyConstant_comp_coeAddCircle :
    ofLocallyConstant IM M p ≫ coeAddCircle IM M p = 0 := by
  ext U : 3
  refine AddCommGrpCat.ext fun (n : LocallyConstant U.unop ℤ) ↦ ?_
  exact (coeAddCircle_app_eq_zero_iff (ofLocallyConstantHom IM M p U.unop n)).2
    ⟨n, n.isLocallyConstant, fun _ ↦ rfl⟩

/-- **The smooth exponential sequence** `ℤ_M ⟶ C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p)` of sheaves of
abelian groups on `M`, with first map `n ↦ n • p` and second map the quotient map. -/
@[expose, simps]
def exponentialShortComplex : ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of M)) :=
  ShortComplex.mk (ofLocallyConstant IM M p) (coeAddCircle IM M p)
    (ofLocallyConstant_comp_coeAddCircle IM M p)

instance mono_ofLocallyConstant : Mono (ofLocallyConstant IM M p) := by
  have (U : (Opens (TopCat.of M))ᵒᵖ) : Mono ((ofLocallyConstant IM M p).hom.app U) :=
    (AddCommGrpCat.mono_iff_injective _).2
      (ofLocallyConstantHom_injective IM M (Fact.out : (0 : ℝ) < p).ne' U.unop)
  have : Mono (ofLocallyConstant IM M p).hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ _

instance epi_coeAddCircle : Epi (coeAddCircle IM M p) :=
  (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat _).1 isLocallySurjective_coeAddCircle

/-- The smooth exponential sequence is exact at `C^∞(-, ℝ)`: on every open set, a smooth real
function with zero class modulo `pℤ` is `n • p` for a locally constant integer-valued `n`. -/
theorem exponentialShortComplex_exact : (exponentialShortComplex IM M p).Exact := by
  refine TopCat.Sheaf.exact_of_isBasis (B := Set.univ)
    (Opens.isBasis_iff_nbhd.2 fun {U _} hx ↦ ⟨U, trivial, hx, le_rfl⟩) fun U _ f hf ↦ ?_
  obtain ⟨n, hn, hfn⟩ := (coeAddCircle_app_eq_zero_iff f).1 hf
  exact ⟨(⟨n, hn⟩ : LocallyConstant U ℤ), ContMDiffMap.ext fun x ↦ (hfn x).symm⟩

/-- **The smooth exponential sequence is short exact**:
`0 ⟶ ℤ_M ⟶ C^∞(-, ℝ) ⟶ C^∞(-, AddCircle p) ⟶ 0` is a short exact sequence of sheaves of abelian
groups on `M`. -/
theorem exponentialShortComplex_shortExact : (exponentialShortComplex IM M p).ShortExact where
  exact := exponentialShortComplex_exact IM M p
  mono_f := mono_ofLocallyConstant IM M p
  epi_g := epi_coeAddCircle IM M p

/-! ### The connecting maps in sheaf cohomology -/

section Cohomology

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The connecting maps of the exponential sequence are surjective.** On a Hausdorff,
`σ`-compact finite-dimensional manifold, every class of `Hⁿ⁺¹(M; ℤ_M)` is the image under the
connecting map of a class of `Hⁿ(M; C^∞(-, AddCircle p))`, since `Hⁿ⁺¹(M; C^∞(-, ℝ)) = 0`. -/
theorem δ_exponentialShortComplex_surjective (n : ℕ) :
    Function.Surjective
      (Sheaf.H.δ (exponentialShortComplex_shortExact IM M p) n (n + 1) rfl) :=
  Sheaf.H.δ_surjective _ n (n + 1) rfl (subsingleton_H_of_pos IM (n + 1) n.succ_pos)

/-- **The connecting maps of the exponential sequence are bijective in positive degrees.** On a
Hausdorff, `σ`-compact finite-dimensional manifold, the connecting map
`Hⁿ(M; C^∞(-, AddCircle p)) ⟶ Hⁿ⁺¹(M; ℤ_M)` is bijective for `n ≥ 1`, since
`Hⁿ(M; C^∞(-, ℝ)) = 0` and `Hⁿ⁺¹(M; C^∞(-, ℝ)) = 0`. -/
theorem δ_exponentialShortComplex_bijective {n : ℕ} (hn : 0 < n) :
    Function.Bijective
      (Sheaf.H.δ (exponentialShortComplex_shortExact IM M p) n (n + 1) rfl) :=
  Sheaf.H.δ_bijective _ n (n + 1) rfl (subsingleton_H_of_pos IM n hn)
    (subsingleton_H_of_pos IM (n + 1) n.succ_pos)

/-- **The connecting maps of the exponential sequence are injective in positive degrees.** On a
Hausdorff, `σ`-compact finite-dimensional manifold, the connecting map
`Hⁿ(M; C^∞(-, AddCircle p)) ⟶ Hⁿ⁺¹(M; ℤ_M)` is injective for `n ≥ 1`, since
`Hⁿ(M; C^∞(-, ℝ)) = 0`. -/
theorem δ_exponentialShortComplex_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective
      (Sheaf.H.δ (exponentialShortComplex_shortExact IM M p) n (n + 1) rfl) :=
  (δ_exponentialShortComplex_bijective IM M p hn).1

/-- **The exponential connecting isomorphism.** On a Hausdorff, `σ`-compact
finite-dimensional manifold `M` and for `n ≥ 1`, the connecting map of the smooth exponential
sequence is an isomorphism `Hⁿ(M; C^∞(-, AddCircle p)) ≃+ Hⁿ⁺¹(M; ℤ_M)`. For `n = 1` and `p = 1`
this is the map `H¹(M; C^∞(-, ℝ / ℤ)) ≃+ H²(M; ℤ_M)` through which the first Chern class of a
circle bundle is read off the class of its transition functions. -/
def exponentialδAddEquiv {n : ℕ} (hn : 0 < n) :
    (smoothSheafAddCommGroup IM 𝓘(ℝ) M (AddCircle p)).H n ≃+
      (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ).H (n + 1) :=
  AddEquiv.ofBijective (Sheaf.H.δ (exponentialShortComplex_shortExact IM M p) n (n + 1) rfl)
    (δ_exponentialShortComplex_bijective IM M p hn)

@[simp]
theorem exponentialδAddEquiv_apply {n : ℕ} (hn : 0 < n)
    (x : (smoothSheafAddCommGroup IM 𝓘(ℝ) M (AddCircle p)).H n) :
    exponentialδAddEquiv IM M p hn x =
      Sheaf.H.δ (exponentialShortComplex_shortExact IM M p) n (n + 1) rfl x :=
  (rfl)

end Cohomology

end TauCeti.smoothSheafAddCommGroup
