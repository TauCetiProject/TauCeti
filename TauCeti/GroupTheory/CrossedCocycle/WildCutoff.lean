/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import Mathlib.Algebra.Group.Subgroup.Basic
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.GroupTheory.Index.Map

/-!
# The wild cutoff of a crossed cocycle

Let a group `Γ` map to a group `Q` by `η : Γ →* Q`, let `Q` act on a group `H` by
`β : Q →* MulAut H`, and let `c` be a crossed cocycle for `β ∘ η`, with lift
`γ ↦ (c γ, η γ) : Γ →* H ⋊[β] Q`. For a subgroup `P` of `Γ`, the **wild cutoff** of `c` in `P` is
the intersection of `P` with the kernel of this lift: the elements of `P` at which both `c` and `η`
are trivial.

For a Langlands parameter `c` of a Weil group `Γ = W_E`, with `P` its wild inertia subgroup, the
wild cutoff is the subgroup of wild inertia on which the parameter is trivial. It lies in
`P ⊓ ker η`, kills `c`, and contains every subgroup of `P ⊓ ker η` killing `c`, so it is the
largest such subgroup (`TauCeti.CrossedCocycle.le_wildCutoff_iff`). It is normal when `P` is, and
it lies in the kernel of the action `β ∘ η` (`TauCeti.CrossedCocycle.wildCutoff_le_ker`), so
both the action and the cocycle are trivial on it. Unlike the kernel
`TauCeti.CrossedCocycle.ker` of the cocycle alone, it is unchanged by gauge
(`TauCeti.CrossedCocycle.wildCutoff_smul`), so it depends only on the gauge class. It is compatible
with pulling back along a homomorphism (`TauCeti.CrossedCocycle.comap_wildCutoff`).

Both conditions in its definition matter. For `Γ = Q`, `η` the identity and the unit cocycle, the
cutoff is `P ⊓ ker η = ⊥`, even for the trivial action: replacing `ker η` by the kernel of the
action would be wrong. For trivial `Q` and a cocycle injective on `P`, the cutoff is again `⊥`,
so it is not `P ⊓ ker η` either.

When `H` is `T₁`, `c` is continuous on `P` with finite image there, `η` is continuous on `P` and `Q`
is discrete, the wild cutoff is open in `P` (`TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf`).
Conversely, a cutoff open in `P` is the open kernel of the lift restricted to `P`, so `c` is locally
constant on `P` if `P` has separately continuous multiplication
(`TauCeti.CrossedCocycle.isLocallyConstant_of_isOpen_wildCutoff_subgroupOf`). If moreover `P` is
compact, `c` has finite image on `P`
(`TauCeti.CrossedCocycle.finite_image_of_isOpen_wildCutoff_subgroupOf`). Thus, for `T₁` `H` and
discrete `Q`, when the parameter and `η` are continuous on compact wild inertia, the wild cutoff is
open in wild inertia exactly when the parameter has finite image there
(`TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_iff`). The analogous criterion for continuous
homomorphisms from compact groups to `T₁` spaces is `MonoidHom.isOpen_ker_iff_finite_range`.

## Main definitions

* `TauCeti.CrossedCocycle.wildCutoff`: the wild cutoff `P ⊓ ker (γ ↦ (c γ, η γ))`.
* `TauCeti.CrossedCocycle.restrictKer`: the homomorphism that a crossed cocycle induces on
  `P ⊓ ker η`.

## Main results

* `TauCeti.CrossedCocycle.mem_wildCutoff`: `γ` lies in the wild cutoff exactly when `γ ∈ P`,
  `c γ = 1` and `η γ = 1`.
* `TauCeti.CrossedCocycle.wildCutoff_eq_inf_ker_inf_ker`: the wild cutoff is `P ⊓ ker η ⊓ ker c`.
* `TauCeti.CrossedCocycle.le_wildCutoff_iff`: the wild cutoff is the largest subgroup of
  `P ⊓ ker η` on which `c` is trivial.
* `TauCeti.CrossedCocycle.wildCutoff_smul`: the wild cutoff is gauge invariant.
* `TauCeti.CrossedCocycle.comap_wildCutoff`: the wild cutoff of a pulled-back cocycle in a
  pulled-back subgroup is the pullback of the wild cutoff.
* `TauCeti.CrossedCocycle.map_ker_restrictKer`: the wild cutoff is the kernel of the homomorphism
  that the cocycle induces on `P ⊓ ker η`. If `P ⊓ ker η` is open in `P`, one is open exactly when
  the other is (`TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_iff_isOpen_ker`).
* `TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf`: for `T₁` `H`, discrete `Q` and
  continuous `η`, the wild cutoff of a continuous cocycle with finite image on `P` is open in `P`.
* `TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_iff`: for compact `P`, `T₁` `H`, discrete
  `Q` and continuous `η`, the wild cutoff of a continuous cocycle is open in `P` exactly when the
  cocycle has finite image on `P`.
* `TauCeti.CrossedCocycle.exists_openSubgroup_inf_le_wildCutoff_of_hasNoSmallSubgroups`: for
  nonarchimedean `P` and a cocycle that is continuous on `P ⊓ ker η`, with coefficients with no
  small subgroups, the cutoff contains the intersection of an open subgroup of `P` with
  `P ⊓ ker η`.
* `TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_of_hasNoSmallSubgroups`: for nonarchimedean
  `P`, continuity of the cocycle on `P ⊓ ker η`, coefficients with no small subgroups and openness
  of the kernel of the action quotient in `P` imply that the cutoff is open.
* `TauCeti.CrossedCocycle.finite_image_of_hasNoSmallSubgroups`: for compact nonarchimedean `P`,
  for example profinite `P`, a cocycle with coefficients with no small subgroups that is continuous
  on the kernel of the action in `P` has finite image on `P` as soon as this kernel has finite index
  in `P`, for example if it is open in `P`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Remark VIII.1.2
  and the proof of Theorem VIII.1.3.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2 and §2.1.
-/

public section

namespace TauCeti

namespace CrossedCocycle

open SemidirectProduct

variable {Γ H Q : Type*} [Group Γ] [Group H] [Group Q] {β : Q →* MulAut H} {η : Γ →* Q}

/-- The **wild cutoff** of a crossed cocycle `c` for `β ∘ η` in a subgroup `P`: the intersection
of `P` with the kernel of the lift `γ ↦ (c γ, η γ)` of `η`, that is, the elements of `P` at which
both `c` and `η` are trivial (`TauCeti.CrossedCocycle.mem_wildCutoff`). -/
def wildCutoff (c : CrossedCocycle (β.comp η)) (P : Subgroup Γ) : Subgroup Γ :=
  P ⊓ c.toSemidirectHom.ker

variable {c : CrossedCocycle (β.comp η)} {P P' : Subgroup Γ} {γ : Γ}

theorem wildCutoff_def (c : CrossedCocycle (β.comp η)) (P : Subgroup Γ) :
    c.wildCutoff P = P ⊓ c.toSemidirectHom.ker :=
  (rfl)

@[simp]
theorem mem_wildCutoff : γ ∈ c.wildCutoff P ↔ γ ∈ P ∧ c γ = 1 ∧ η γ = 1 := by
  simp [wildCutoff_def, SemidirectProduct.ext_iff]

/-- The wild cutoff is the intersection of `P`, the kernel of `η` and the kernel of the cocycle. If
`η` is trivial on `P`, it is the subgroup of `P` on which the cocycle is trivial. -/
theorem wildCutoff_eq_inf_ker_inf_ker : c.wildCutoff P = P ⊓ η.ker ⊓ c.ker := by
  ext
  simp [and_comm, and_left_comm]

/-- The wild cutoff lies in `P ⊓ ker η`. -/
theorem wildCutoff_le : c.wildCutoff P ≤ P ⊓ η.ker :=
  fun _ hγ ↦ ⟨(mem_wildCutoff.mp hγ).1, (mem_wildCutoff.mp hγ).2.2⟩

theorem wildCutoff_le_left : c.wildCutoff P ≤ P :=
  inf_le_left

/-- The wild cutoff lies in the kernel of the action `β ∘ η`. -/
theorem wildCutoff_le_ker : c.wildCutoff P ≤ (β.comp η).ker :=
  fun _ hγ ↦ by simp [(mem_wildCutoff.mp hγ).2.2]

/-- A crossed cocycle is trivial on its wild cutoff. -/
theorem apply_eq_one_of_mem_wildCutoff (hγ : γ ∈ c.wildCutoff P) : c γ = 1 :=
  (mem_wildCutoff.mp hγ).2.1

/-- The wild cutoff is the largest subgroup of `P ⊓ ker η` on which `c` is trivial. -/
theorem le_wildCutoff_iff {U : Subgroup Γ} :
    U ≤ c.wildCutoff P ↔ U ≤ P ⊓ η.ker ∧ ∀ γ ∈ U, c γ = 1 := by
  refine ⟨fun h ↦ ⟨h.trans wildCutoff_le, fun _ hγ ↦ apply_eq_one_of_mem_wildCutoff (h hγ)⟩,
    fun ⟨hU, hc⟩ γ hγ ↦ mem_wildCutoff.mpr ⟨(hU hγ).1, hc γ hγ, (hU hγ).2⟩⟩

/-- The wild cutoff in a normal subgroup is normal. -/
instance [P.Normal] : (c.wildCutoff P).Normal :=
  inferInstanceAs (P ⊓ c.toSemidirectHom.ker).Normal

theorem wildCutoff_mono (h : P ≤ P') : c.wildCutoff P ≤ c.wildCutoff P' :=
  inf_le_inf_right _ h

/-- The wild cutoff of the unit cocycle is `P ⊓ ker η`. -/
@[simp]
theorem wildCutoff_one : (1 : CrossedCocycle (β.comp η)).wildCutoff P = P ⊓ η.ker := by
  ext
  simp

/-- The wild cutoff is unchanged by gauge. -/
@[simp]
theorem wildCutoff_smul (h : H) (c : CrossedCocycle (β.comp η)) (P : Subgroup Γ) :
    (h • c).wildCutoff P = c.wildCutoff P := by
  ext γ
  simp only [mem_wildCutoff, smul_apply, MonoidHom.comp_apply]
  -- Where `η γ = 1` the action is trivial, so gauge conjugates `c γ` by `h`.
  constructor <;> rintro ⟨hγ, hc, hη⟩ <;> simp_all

/-- Pulling back along `f : Δ →* Γ`: if `c'` is the crossed cocycle `c ∘ f` for the pulled-back
action, then its wild cutoff in `P.comap f` is the pullback of the wild cutoff of `c` in `P`. -/
theorem comap_wildCutoff {Δ : Type*} [Group Δ] (f : Δ →* Γ)
    {c' : CrossedCocycle (β.comp (η.comp f))} (hc' : ∀ δ, c' δ = c (f δ)) :
    (c.wildCutoff P).comap f = c'.wildCutoff (P.comap f) := by
  ext
  simp [hc']

/-- The restriction of a crossed cocycle `c` for `β ∘ η` to `P ⊓ ker η`, as a homomorphism: the
action is trivial there. The group `P ⊓ ker η` is written as the subgroup `η.ker.subgroupOf P` of
`P`. -/
def restrictKer (c : CrossedCocycle (β.comp η)) (P : Subgroup Γ) : η.ker.subgroupOf P →* H where
  toFun x := c (x : P)
  map_one' := by simp
  map_mul' x y := by
    have hx := MonoidHom.mem_ker.mp (Subgroup.mem_subgroupOf.mp x.property)
    simp [c.apply_mul, hx]

@[simp]
theorem restrictKer_apply (x : η.ker.subgroupOf P) : c.restrictKer P x = c (x : P) :=
  (rfl)

/-- The wild cutoff, as a subgroup of `P`, is the kernel of the homomorphism that `c` induces on
`P ⊓ ker η`. -/
theorem map_ker_restrictKer :
    (c.restrictKer P).ker.map (η.ker.subgroupOf P).subtype = (c.wildCutoff P).subgroupOf P := by
  ext x
  simp [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, and_comm]

/-- The wild cutoff, as a subgroup of `P`, is the kernel of the lift `γ ↦ (c γ, η γ)` restricted
to `P`. -/
private theorem ker_toSemidirectHom_comp_subtype (c : CrossedCocycle (β.comp η))
    (P : Subgroup Γ) :
    (c.toSemidirectHom.comp P.subtype).ker = (c.wildCutoff P).subgroupOf P := by
  rw [wildCutoff_def, Subgroup.inf_subgroupOf_left, Subgroup.subgroupOf, MonoidHom.comap_ker]

section Topology

variable [TopologicalSpace Γ]

/-- If `c` is continuous on `P ⊓ ker η`, then so is the homomorphism that it induces there. -/
theorem continuous_restrictKer [TopologicalSpace H] (hc : ContinuousOn c (P ∩ η.ker)) :
    Continuous (c.restrictKer P) :=
  hc.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal) fun x ↦
    ⟨x.val.property, Subgroup.mem_subgroupOf.mp x.property⟩

/-- If the kernel of the action quotient is open in `P`, the wild cutoff is open in `P` exactly when
the homomorphism that `c` induces on `P ⊓ ker η` has open kernel. -/
theorem isOpen_wildCutoff_subgroupOf_iff_isOpen_ker (hη : IsOpen (η.ker.subgroupOf P : Set P)) :
    IsOpen ((c.wildCutoff P).subgroupOf P : Set P) ↔
      IsOpen ((c.restrictKer P).ker : Set (η.ker.subgroupOf P)) := by
  rw [← map_ker_restrictKer, Subgroup.coe_map, Subgroup.coe_subtype]
  exact hη.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.symm

/-- If `c` is continuous on `P` with finite image there, with values in the `T₁` group `H`, and `η`
is continuous on `P` with values in the discrete group `Q`, then the wild cutoff of `c` is open
in `P`. -/
theorem isOpen_wildCutoff_subgroupOf [TopologicalSpace H] [T1Space H] [TopologicalSpace Q]
    [DiscreteTopology Q] (hc : ContinuousOn c P) (hfin : (c '' P).Finite)
    (hη : ContinuousOn η P) : IsOpen ((c.wildCutoff P).subgroupOf P : Set P) := by
  -- The restriction of `c` to `P` is continuous with finite range, hence locally constant.
  have hc₁ : IsOpen {p : P | c p = 1} :=
    (IsLocallyConstant.of_continuous_of_finite_range hc.domRestrict
      (by rwa [Set.range_domRestrict])).isOpen_fiber 1
  have hη₁ : IsOpen {p : P | η p = 1} := hη.domRestrict.isOpen_preimage {1} (isOpen_discrete _)
  have hcut : ((c.wildCutoff P).subgroupOf P : Set P) = {p : P | c p = 1} ∩ {p : P | η p = 1} := by
    ext p
    simp [Subgroup.mem_subgroupOf]
  rw [hcut]
  exact hc₁.inter hη₁

/-- If the wild cutoff of `c` is open in `P`, then `c` is locally constant on `P`. -/
theorem isLocallyConstant_of_isOpen_wildCutoff_subgroupOf [SeparatelyContinuousMul P]
    (h : IsOpen ((c.wildCutoff P).subgroupOf P : Set P)) : IsLocallyConstant fun p : P ↦ c p := by
  have h' := (c.toSemidirectHom.comp P.subtype).isLocallyConstant_of_isOpen_ker
    ((ker_toSemidirectHom_comp_subtype c P).symm ▸ h)
  simpa [Function.comp_def] using h'.comp SemidirectProduct.left

/-- If `P` is compact and the wild cutoff of `c` is open in `P`, then `c` has finite image on
`P`. -/
theorem finite_image_of_isOpen_wildCutoff_subgroupOf [SeparatelyContinuousMul P]
    (hP : IsCompact (P : Set Γ)) (h : IsOpen ((c.wildCutoff P).subgroupOf P : Set P)) :
    (c '' P).Finite := by
  have := isCompact_iff_compactSpace.mp hP
  rw [Set.image_eq_range]
  exact (isLocallyConstant_of_isOpen_wildCutoff_subgroupOf h).range_finite

/-- For compact `P` with separately continuous multiplication, a cocycle continuous on `P` with
values in the `T₁` group `H`, and `η` continuous on `P` with values in the discrete group `Q`, the
wild cutoff of `c` is open in `P` exactly when `c` has finite image on `P`. -/
theorem isOpen_wildCutoff_subgroupOf_iff [SeparatelyContinuousMul P] [TopologicalSpace H]
    [T1Space H] [TopologicalSpace Q] [DiscreteTopology Q] (hP : IsCompact (P : Set Γ))
    (hc : ContinuousOn c P) (hη : ContinuousOn η P) :
    IsOpen ((c.wildCutoff P).subgroupOf P : Set P) ↔ (c '' P).Finite :=
  ⟨finite_image_of_isOpen_wildCutoff_subgroupOf hP,
    fun hfin ↦ isOpen_wildCutoff_subgroupOf hc hfin hη⟩

/-- On a nonarchimedean subgroup `P`, the wild cutoff of a cocycle with values in a group with no
small subgroups contains the intersection of an open subgroup of `P` with the kernel of the action
quotient. The cocycle only has to be continuous on `P ⊓ ker η`. -/
theorem exists_openSubgroup_inf_le_wildCutoff_of_hasNoSmallSubgroups [NonarchimedeanGroup P]
    [TopologicalSpace H] (hc : Continuous (c.restrictKer P)) (hH : HasNoSmallSubgroups H) :
    ∃ V : OpenSubgroup P,
      (V : Subgroup P) ⊓ η.ker.subgroupOf P ≤ (c.wildCutoff P).subgroupOf P := by
  -- On `K` the action is trivial, so `c` restricts to a continuous homomorphism.
  let K := η.ker.subgroupOf P
  let f : K →ₜ* H := ⟨c.restrictKer P, hc⟩
  -- It kills every subgroup of `K` inside some neighbourhood `N` of `1`, and `N` contains the trace
  -- on `K` of an open subgroup `V` of `P`.
  obtain ⟨N, hN, hker⟩ := f.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups hH
  obtain ⟨u, hu, huN⟩ := mem_nhds_subtype _ _ _ |>.mp hN
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean u hu
  refine ⟨V, ?_⟩
  rw [← map_ker_restrictKer, ← Subgroup.subgroupOf_map_subtype]
  exact Subgroup.map_mono (hker _ fun _ hx ↦ huN (hV hx))

/-- On a nonarchimedean subgroup `P`, a cocycle with values in a group with no small subgroups has
open wild cutoff if the kernel of the action quotient is open in `P` and the cocycle is continuous
on this kernel in `P`. -/
theorem isOpen_wildCutoff_subgroupOf_of_hasNoSmallSubgroups [NonarchimedeanGroup P]
    [TopologicalSpace H] (hc : Continuous (c.restrictKer P))
    (hη : IsOpen (η.ker.subgroupOf P : Set P))
    (hH : HasNoSmallSubgroups H) :
    IsOpen ((c.wildCutoff P).subgroupOf P : Set P) := by
  obtain ⟨V, hV⟩ := exists_openSubgroup_inf_le_wildCutoff_of_hasNoSmallSubgroups hc hH
  exact Subgroup.isOpen_mono hV (V.isOpen.inter hη)

/-- A cocycle on a compact nonarchimedean subgroup, for example a profinite subgroup, has finite
image when its coefficients have no small subgroups, the kernel of the action has finite index
there, and the cocycle is continuous on this kernel. The action does not have to be continuous. If
the kernel of the action is open in the subgroup, then it has finite index by compactness. -/
theorem finite_image_of_hasNoSmallSubgroups {α : Γ →* MulAut H} {d : CrossedCocycle α}
    [NonarchimedeanGroup P] [TopologicalSpace H] (hP : IsCompact (P : Set Γ))
    (hd : ContinuousOn d (P ∩ α.ker)) [(α.ker.subgroupOf P).FiniteIndex]
    (hH : HasNoSmallSubgroups H) :
    (d '' P).Finite := by
  -- The wild cutoff is defined for actions of the form `β.comp η`; take `β := MonoidHom.id _` and
  -- `η := α`. By structure eta `(MonoidHom.id _).comp α` is definitionally `α`, so `d` is a cocycle
  -- for it, and `hd` and the conclusion are the statements about `d'`.
  let d' : CrossedCocycle ((MonoidHom.id (MulAut H)).comp α) := d
  have := isCompact_iff_compactSpace.mp hP
  obtain ⟨V, hV⟩ :=
    exists_openSubgroup_inf_le_wildCutoff_of_hasNoSmallSubgroups (c := d') (η := α)
      (continuous_restrictKer hd) hH
  have : (V : Subgroup P).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  -- So the kernel of the lift `γ ↦ (d γ, α γ)` has finite index in `P`, and its range is finite.
  have h := (MonoidHom.finite_range_of_le_ker _
    (hV.trans_eq (ker_toSemidirectHom_comp_subtype d' P).symm)).image SemidirectProduct.left
  rw [Set.image_eq_range]
  simpa [← Set.range_comp, Function.comp_def, d'] using h

end Topology

end CrossedCocycle

end TauCeti
