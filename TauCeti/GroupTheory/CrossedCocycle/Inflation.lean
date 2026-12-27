/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Restriction.Basic
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Inflation and descent of crossed cocycles

Let a group `Γ` act on a group `H` by `α : Γ →* MulAut H`, and let `P` be a normal subgroup of
`Γ` acting trivially, so that `α` factors through an action `α'` of `Γ ⧸ P`; the factorization is
recorded by the hypothesis `hα : ∀ γ : Γ, α' γ = α γ`. When `P ≤ α.ker`, the canonical choice is
`α' = QuotientGroup.lift P α hP`, with `hα` given by `QuotientGroup.lift_mk`.

**Inflation** sends a crossed cocycle `d` for `α'` to the crossed cocycle `γ ↦ d γ` for `α`, which
is trivial on `P`. Conversely a crossed cocycle `c` for `α` that is trivial on `P` is constant on
the cosets of `P`, so it **descends** to the crossed cocycle `γ ↦ c γ` of `Γ ⧸ P`. These are
inverse bijections between the crossed cocycles for `α'` and those for `α` trivial on `P`
(`TauCeti.CrossedCocycle.inflateEquiv`), and both commute with gauge. Since the gauge group `H` is
the same on both sides, inflation is injective on gauge classes, and its image consists of the
classes of cocycles trivial on `P` (`TauCeti.CrossedCocycle.GaugeClass.range_inflate`).

The factorization `hα` forces `P` to act trivially, since `α p = α' 1 = 1` for `p ∈ P`
(`TauCeti.QuotientGroup.le_ker_of_forall_eq`). So the construction does not apply to a subgroup
acting nontrivially: for `C₂` acting on `ℤ` by negation, no action of the trivial quotient
`C₂ ⧸ C₂` induces it, although the unit cocycle is trivial on all of `C₂`.

For normal subgroups `P' ≤ P` acting trivially, triviality on `P` implies triviality on `P'`, so
inflating to `Γ` and descending to `Γ ⧸ P'` is an injective map from the crossed cocycles of
`Γ ⧸ P` to those of `Γ ⧸ P'` (`TauCeti.CrossedCocycle.inflateOfLE`), compatible with identities and
composition. For a Langlands parameter of a Weil group `W_E` and open normal subgroups `P` of wild
inertia, these are the transition maps between the parameters trivial on `P` and those trivial on
the smaller `P'`.

When `Γ` is a topological group and `Γ ⧸ P` carries the quotient topology, a crossed cocycle of
`Γ ⧸ P` is continuous exactly when its inflation is
(`TauCeti.CrossedCocycle.continuous_inflate_iff`), so descent and inflation restrict to the
continuous crossed cocycles.

The cocycles of `TauCeti.NonabelianH1` have a related descent,
`TauCeti.NonabelianH1.Cocycle.descend`, for a normal subgroup `N` that need not act trivially; it
lands in the fixed points of `N` and assumes continuous cocycles for a `MulDistribMulAction`.

## Main definitions

* `TauCeti.CrossedCocycle.inflate`: inflation `γ ↦ d γ` of a crossed cocycle of `Γ ⧸ P`.
* `TauCeti.CrossedCocycle.descend`: the crossed cocycle of `Γ ⧸ P` induced by a crossed cocycle
  trivial on `P`.
* `TauCeti.CrossedCocycle.inflateEquiv`: the bijection between the crossed cocycles of `Γ ⧸ P` and
  the crossed cocycles of `Γ` trivial on `P`.
* `TauCeti.CrossedCocycle.inflateOfLE`: inflation from `Γ ⧸ P` to `Γ ⧸ P'` for `P' ≤ P`.
* `TauCeti.CrossedCocycle.GaugeClass.inflate`: inflation of gauge classes.

## Main results

* `TauCeti.CrossedCocycle.exists_comap_eq_iff`: for a surjection `f`, a crossed cocycle is a
  restriction along `f` exactly when it is trivial on the kernel of `f`.
* `TauCeti.CrossedCocycle.inflate_descend` and `TauCeti.CrossedCocycle.descend_inflate`:
  descent and inflation are inverse.
* `TauCeti.CrossedCocycle.inflate_eq_comap` and
  `TauCeti.CrossedCocycle.GaugeClass.inflate_eq_comap`: for the action
  `α'.comp (QuotientGroup.mk' P)`, inflation is restriction along the quotient map.
* `TauCeti.CrossedCocycle.eq_descend_iff`: the descent is the unique crossed cocycle of `Γ ⧸ P`
  whose inflation is the given cocycle.
* `TauCeti.CrossedCocycle.inflate_smul` and `TauCeti.CrossedCocycle.descend_smul`: inflation and
  descent commute with gauge.
* `TauCeti.CrossedCocycle.isLocallyConstant_iff_eventually_eq_one` and
  `TauCeti.CrossedCocycle.isLocallyConstant_of_isOpen`: a crossed cocycle is locally constant
  exactly when it is trivial near `1`, for instance on an open subgroup.
* `TauCeti.CrossedCocycle.inflateOfLE_injective`: inflation from `Γ ⧸ P` to `Γ ⧸ P'` is
  injective; it is compatible with identity (`TauCeti.CrossedCocycle.inflateOfLE_self`) and
  composition (`TauCeti.CrossedCocycle.inflateOfLE_inflateOfLE`).
* `TauCeti.CrossedCocycle.GaugeClass.inflate_injective`: inflation is injective on gauge classes.
* `TauCeti.CrossedCocycle.continuous_inflate_iff` and
  `TauCeti.CrossedCocycle.continuous_descend_iff`: inflation and descent preserve and reflect
  continuity.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Remark VIII.1.2
  and the proof of Theorem VIII.1.3.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Group Γ] [Group H] {α : Γ →* MulAut H}

/-- A crossed cocycle trivial on `P` is constant on the left cosets `γ * P`. -/
theorem apply_mul_of_mem {P : Subgroup Γ} {c : CrossedCocycle α} (hc : ∀ p ∈ P, c p = 1)
    (γ : Γ) {p : Γ} (hp : p ∈ P) : c (γ * p) = c γ := by
  simp [c.apply_mul, hc p hp]

/-- **A crossed cocycle trivial on a normal subgroup has values fixed by this subgroup.** See Serre,
*Galois Cohomology*, I.5.8. -/
theorem map_apply_of_mem_normal {N : Subgroup Γ} [N.Normal] {c : CrossedCocycle α}
    (hc : ∀ n ∈ N, c n = 1) (γ : Γ) {n : Γ} (hn : n ∈ N) : α n (c γ) = c γ := by
  have h := apply_mul_of_mem hc γ (Subgroup.Normal.conj_mem' ‹_› n hn γ)
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, c.apply_mul, hc n hn, one_mul] at h

/-- Gauge preserves triviality on a subgroup acting trivially. -/
theorem smul_apply_eq_one_of_mem {P : Subgroup Γ} (hP : P ≤ α.ker) {c : CrossedCocycle α}
    (hc : ∀ p ∈ P, c p = 1) (h : H) {p : Γ} (hp : p ∈ P) : (h • c) p = 1 := by
  simp [hc p hp, MonoidHom.mem_ker.mp (hP hp)]

variable {P : Subgroup Γ} [P.Normal] {α' : Γ ⧸ P →* MulAut H}

/-! ### Inflation and descent -/

section Inflate

/-- **Inflation** of a crossed cocycle `d` of `Γ ⧸ P` for `α'` to the crossed cocycle
`γ ↦ d γ` of `Γ` for an action `α` factoring through `α'`. -/
def inflate (d : CrossedCocycle α') (hα : ∀ γ : Γ, α' γ = α γ) : CrossedCocycle α where
  toFun γ := d γ
  map_mul' γ δ := by rw [QuotientGroup.mk_mul, d.apply_mul, hα]

variable (hα : ∀ γ : Γ, α' γ = α γ)

@[simp]
theorem inflate_apply (d : CrossedCocycle α') (γ : Γ) : d.inflate hα γ = d γ :=
  (rfl)

/-- An inflated crossed cocycle is trivial on `P`. -/
theorem inflate_apply_of_mem (d : CrossedCocycle α') {p : Γ} (hp : p ∈ P) :
    d.inflate hα p = 1 := by
  rw [inflate_apply, (QuotientGroup.eq_one_iff p).mpr hp, apply_one]

@[simp]
theorem inflate_one : (1 : CrossedCocycle α').inflate hα = 1 :=
  ext fun _ ↦ by simp

/-- Inflation commutes with gauge. -/
@[simp]
theorem inflate_smul (h : H) (d : CrossedCocycle α') : (h • d).inflate hα = h • d.inflate hα :=
  ext fun _ ↦ by simp [hα]

/-- For the action `α'.comp (QuotientGroup.mk' P)`, inflation is restriction along the quotient
map. -/
@[simp]
theorem inflate_eq_comap (d : CrossedCocycle α')
    (hα' : ∀ γ : Γ, α' γ = α'.comp (QuotientGroup.mk' P) γ) :
    d.inflate hα' = d.comap (QuotientGroup.mk' P) :=
  ext fun γ ↦ by rw [inflate_apply, comap_apply, QuotientGroup.mk'_apply]

/-- Inflation from `Γ ⧸ P` to `Γ` is injective. -/
theorem inflate_injective : Function.Injective fun d : CrossedCocycle α' ↦ d.inflate hα :=
  fun _ _ h ↦ comap_injective (QuotientGroup.mk'_surjective P)
    (ext fun γ ↦ by simpa using congr($h γ))

@[simp]
theorem inflate_inj {d d' : CrossedCocycle α'} : d.inflate hα = d'.inflate hα ↔ d = d' :=
  (inflate_injective hα).eq_iff

/-- The crossed cocycle of `Γ ⧸ P` for `α'` induced by a crossed cocycle `c` of `Γ` for `α` that
is trivial on `P`: its value at the class of `γ` is `c γ` (`TauCeti.CrossedCocycle.descend_apply`).
-/
def descend (c : CrossedCocycle α) (hc : ∀ p ∈ P, c p = 1) : CrossedCocycle α' where
  toFun q := Quotient.liftOn' q c fun γ δ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h
    simpa using (apply_mul_of_mem hc γ h).symm
  map_mul' q r := by
    induction q using QuotientGroup.induction_on with | H γ =>
    induction r using QuotientGroup.induction_on with | H δ =>
    rw [← QuotientGroup.mk_mul, hα]
    exact c.apply_mul γ δ

@[simp]
theorem descend_apply (c : CrossedCocycle α) (hc : ∀ p ∈ P, c p = 1) (γ : Γ) :
    c.descend hα hc γ = c γ :=
  (rfl)

/-- A crossed cocycle of a group `Δ` for an action through a surjective homomorphism `f : Δ →* M`
is the restriction of a crossed cocycle of `M` exactly when it is trivial on the kernel of `f`. The
crossed cocycle of `M` is unique by `TauCeti.CrossedCocycle.comap_injective`. -/
theorem exists_comap_eq_iff {M Δ : Type*} [Monoid M] [Group Δ] {β : M →* MulAut H} {f : Δ →* M}
    (hf : Function.Surjective f) {c : CrossedCocycle (β.comp f)} :
    (∃ d : CrossedCocycle β, d.comap f = c) ↔ ∀ δ ∈ f.ker, c δ = 1 := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨d, rfl⟩ δ hδ
    rw [comap_apply, MonoidHom.mem_ker.mp hδ, d.apply_one]
  · -- `QuotientGroup.quotientKerEquivOfSurjective` needs a group as target.
    let e : Δ ⧸ f.ker ≃* M := MulEquiv.ofBijective (QuotientGroup.lift f.ker f le_rfl)
      ⟨(QuotientGroup.injective_lift_iff f.ker f le_rfl).mpr rfl,
        QuotientGroup.lift_surjective_of_surjective f.ker f hf le_rfl⟩
    have he (δ : Δ) : e δ = f δ := QuotientGroup.lift_mk f.ker le_rfl δ
    -- Descend `c` to the quotient by the kernel, and transport the descent along `e.symm`.
    have hβ (δ : Δ) : β.comp e.toMonoidHom δ = β.comp f δ := congrArg β (he δ)
    let d := c.descend hβ hc
    refine ⟨⟨fun γ ↦ d (e.symm γ), fun γ γ' ↦ ?_⟩, ext fun δ ↦ (comap_apply _ f δ).trans ?_⟩
    · rw [map_mul, d.apply_mul]
      exact congrArg (fun x ↦ d (e.symm γ) * β x (d (e.symm γ'))) (e.apply_symm_apply γ)
    · exact (congrArg d (e.symm_apply_eq.mpr (he δ).symm)).trans (descend_apply _ c hc δ)

/-- Inflating the descent of a crossed cocycle recovers it. -/
@[simp]
theorem inflate_descend (c : CrossedCocycle α) (hc : ∀ p ∈ P, c p = 1) :
    (c.descend hα hc).inflate hα = c :=
  ext fun _ ↦ by simp

/-- Descending the inflation of a crossed cocycle of `Γ ⧸ P` recovers it. -/
@[simp]
theorem descend_inflate (d : CrossedCocycle α') :
    (d.inflate hα).descend hα (fun _ hp ↦ d.inflate_apply_of_mem hα hp) = d :=
  inflate_injective hα (inflate_descend hα _ _)

/-- **Uniqueness of descent**: the descent of `c` is the only crossed cocycle of `Γ ⧸ P` whose
inflation is `c`. -/
theorem eq_descend_iff {c : CrossedCocycle α} (hc : ∀ p ∈ P, c p = 1) {d : CrossedCocycle α'} :
    d = c.descend hα hc ↔ d.inflate hα = c := by
  rw [← inflate_inj hα, inflate_descend]

@[simp]
theorem descend_one :
    (1 : CrossedCocycle α).descend hα (fun p _ ↦ one_apply p) = (1 : CrossedCocycle α') :=
  ((eq_descend_iff hα _).mpr (inflate_one hα)).symm

/-- Descent commutes with gauge. -/
@[simp]
theorem descend_smul (h : H) (c : CrossedCocycle α) (hc : ∀ p ∈ P, (h • c) p = 1) :
    (h • c).descend hα hc = h • c.descend hα fun p hp ↦ by
      simpa using smul_apply_eq_one_of_mem (QuotientGroup.le_ker_of_forall_eq hα) hc h⁻¹ hp :=
  ((eq_descend_iff hα _).mpr (by simp)).symm

/-- Inflation is a bijection from the crossed cocycles of `Γ ⧸ P` for `α'` onto the crossed
cocycles of `Γ` for `α` trivial on `P`, with inverse descent. -/
def inflateEquiv : CrossedCocycle α' ≃ {c : CrossedCocycle α // ∀ p ∈ P, c p = 1} where
  toFun d := ⟨d.inflate hα, fun _ hp ↦ d.inflate_apply_of_mem hα hp⟩
  invFun c := c.val.descend hα c.property
  left_inv := descend_inflate hα
  right_inv c := Subtype.ext (inflate_descend hα c.val c.property)

@[simp]
theorem coe_inflateEquiv_apply (d : CrossedCocycle α') :
    (inflateEquiv hα d : CrossedCocycle α) = d.inflate hα :=
  (rfl)

@[simp]
theorem inflateEquiv_symm_apply (c : {c : CrossedCocycle α // ∀ p ∈ P, c p = 1}) :
    (inflateEquiv hα).symm c = c.val.descend hα c.property :=
  (rfl)

end Inflate

/-! ### Inflation between quotients -/

section InflateOfLE

variable {P' P'' : Subgroup Γ} [P'.Normal] [P''.Normal] {α'' : Γ ⧸ P' →* MulAut H}
  {α''' : Γ ⧸ P'' →* MulAut H}

/-- **Inflation** from `Γ ⧸ P` to `Γ ⧸ P'` for `P' ≤ P` and compatible actions: the crossed
cocycle of `Γ ⧸ P'` whose value at the class of `γ` is the value of `d` at the class of `γ`
(`TauCeti.CrossedCocycle.inflateOfLE_apply`). -/
def inflateOfLE (d : CrossedCocycle α') (hP : P' ≤ P) (hα : ∀ γ : Γ, α' γ = α'' γ) :
    CrossedCocycle α'' :=
  (d.inflate (α := α''.comp (QuotientGroup.mk' P')) fun γ ↦ by simpa using hα γ).descend
    (fun _ ↦ by simp) fun _ hp ↦ d.inflate_apply_of_mem _ (hP hp)

variable (hP : P' ≤ P) (hα : ∀ γ : Γ, α' γ = α'' γ)

@[simp]
theorem inflateOfLE_apply (d : CrossedCocycle α') (γ : Γ) :
    d.inflateOfLE hP hα γ = d γ :=
  (rfl)

/-- Inflating to `Γ ⧸ P'` and then to `Γ` is inflation to `Γ`. -/
@[simp]
theorem inflate_inflateOfLE (d : CrossedCocycle α') (hα' : ∀ γ : Γ, α'' γ = α γ) :
    (d.inflateOfLE hP hα).inflate hα' = d.inflate fun γ ↦ (hα γ).trans (hα' γ) :=
  ext fun _ ↦ by simp

@[simp]
theorem inflateOfLE_one : (1 : CrossedCocycle α').inflateOfLE hP hα = 1 :=
  ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H γ => simp

/-- Inflation from `Γ ⧸ P` to itself is the identity. -/
@[simp]
theorem inflateOfLE_self (d : CrossedCocycle α') : d.inflateOfLE le_rfl (fun _ ↦ rfl) = d :=
  ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H γ => simp

/-- Inflation from `Γ ⧸ P` to `Γ ⧸ P'` and then to `Γ ⧸ P''` is inflation to `Γ ⧸ P''`. -/
@[simp]
theorem inflateOfLE_inflateOfLE (d : CrossedCocycle α') (hP' : P'' ≤ P')
    (hα' : ∀ γ : Γ, α'' γ = α''' γ) :
    (d.inflateOfLE hP hα).inflateOfLE hP' hα' =
      d.inflateOfLE (hP'.trans hP) fun γ ↦ (hα γ).trans (hα' γ) :=
  ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H γ => simp

/-- Inflation from `Γ ⧸ P` to `Γ ⧸ P'` is injective. -/
theorem inflateOfLE_injective :
    Function.Injective fun d : CrossedCocycle α' ↦ d.inflateOfLE hP hα :=
  fun _ _ h ↦ comap_injective (QuotientGroup.mk'_surjective P)
    (ext fun γ ↦ by simpa using congr($h (γ : Γ ⧸ P')))

@[simp]
theorem inflateOfLE_inj {d d' : CrossedCocycle α'} :
    d.inflateOfLE hP hα = d'.inflateOfLE hP hα ↔ d = d' :=
  (inflateOfLE_injective hP hα).eq_iff

/-- Inflation between quotients commutes with gauge. -/
@[simp]
theorem inflateOfLE_smul (h : H) (d : CrossedCocycle α') :
    (h • d).inflateOfLE hP hα = h • d.inflateOfLE hP hα :=
  ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H γ => simp [hα]

end InflateOfLE

/-! ### Gauge classes -/

namespace GaugeClass

/-- Inflation of gauge classes, induced by inflating each representative. -/
def inflate (x : GaugeClass α') (hα : ∀ γ : Γ, α' γ = α γ) : GaugeClass α :=
  MulActionHom.orbitRelQuotientMap
    (σ := id) ⟨fun d ↦ d.inflate hα, fun h d ↦ inflate_smul hα h d⟩ x

variable (hα : ∀ γ : Γ, α' γ = α γ)

@[simp]
theorem inflate_mk (d : CrossedCocycle α') :
    inflate (Quotient.mk'' d) hα = Quotient.mk'' (d.inflate hα) :=
  MulActionHom.orbitRelQuotientMap_mk _ d

/-- For the action `α'.comp (QuotientGroup.mk' P)`, inflation of gauge classes is restriction
along the quotient map. -/
@[simp]
theorem inflate_eq_comap (x : GaugeClass α')
    (hα' : ∀ γ : Γ, α' γ = α'.comp (QuotientGroup.mk' P) γ) :
    x.inflate hα' = x.comap (QuotientGroup.mk' P) := by
  induction x using Quotient.inductionOn with | h d =>
  rw [inflate_mk, comap_mk, CrossedCocycle.inflate_eq_comap]

/-- Inflation is injective on gauge classes: two crossed cocycles of `Γ ⧸ P` whose inflations are
gauge equivalent are already gauge equivalent. -/
theorem inflate_injective : Function.Injective fun x : GaugeClass α' ↦ x.inflate hα :=
  MulActionHom.orbitRelQuotientMap_injective _ (CrossedCocycle.inflate_injective hα)
    Function.surjective_id

@[simp]
theorem inflate_inj {x y : GaugeClass α'} : x.inflate hα = y.inflate hα ↔ x = y :=
  (inflate_injective hα).eq_iff

/-- The gauge classes inflated from `Γ ⧸ P` are the classes of crossed cocycles trivial on `P`. -/
theorem range_inflate :
    Set.range (fun x : GaugeClass α' ↦ x.inflate hα) =
      {x | ∃ c : CrossedCocycle α, (∀ p ∈ P, c p = 1) ∧ Quotient.mk'' c = x} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with | h d =>
    exact ⟨d.inflate hα, fun _ hp ↦ d.inflate_apply_of_mem hα hp, (inflate_mk hα d).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨Quotient.mk'' (c.descend hα hc), by simp⟩

end GaugeClass

/-! ### Continuity -/

section LocallyConstant

variable [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]

/-- A crossed cocycle is locally constant exactly when it is trivial near `1`. There is no condition
on the action. -/
theorem isLocallyConstant_iff_eventually_eq_one {c : CrossedCocycle α} :
    IsLocallyConstant c ↔ ∀ᶠ γ in nhds (1 : Γ), c γ = 1 := by
  refine ⟨fun hc ↦ by simpa using hc.eventually_eq 1, fun hc ↦ ?_⟩
  have hker : IsOpen (c.ker : Set Γ) :=
    c.ker.isOpen_of_mem_nhds (g := 1) (hc.mono fun _ ↦ mem_ker.2)
  exact isLocallyConstant_of_isOpen_rightTranslationStabilizer <| Subgroup.isOpen_mono
    (fun _ hp ↦ mem_rightTranslationStabilizer.2 fun γ ↦
      apply_mul_of_mem (fun _ ↦ mem_ker.1) γ hp) hker

/-- A crossed cocycle that is trivial on an open subgroup is locally constant. -/
theorem isLocallyConstant_of_isOpen {U : Subgroup Γ} (hU : IsOpen (U : Set Γ))
    {c : CrossedCocycle α} (hc : ∀ u ∈ U, c u = 1) : IsLocallyConstant c :=
  isLocallyConstant_iff_eventually_eq_one.2 (Filter.mem_of_superset (hU.mem_nhds U.one_mem) hc)

end LocallyConstant

section Topology

variable [TopologicalSpace Γ] [TopologicalSpace H] (hα : ∀ γ : Γ, α' γ = α γ)

/-- A crossed cocycle of `Γ ⧸ P`, with the quotient topology, is continuous exactly when its
inflation is. -/
@[simp]
theorem continuous_inflate_iff {d : CrossedCocycle α'} :
    Continuous (d.inflate hα) ↔ Continuous d := by
  have hd : ⇑(d.inflate hα) = d ∘ QuotientGroup.mk := funext (inflate_apply hα d)
  rw [hd, ← (QuotientGroup.isQuotientMap_mk P).continuous_iff]

/-- The descent of a crossed cocycle trivial on `P` is continuous exactly when the crossed cocycle
is. -/
@[simp]
theorem continuous_descend_iff {c : CrossedCocycle α} (hc : ∀ p ∈ P, c p = 1) :
    Continuous (c.descend hα hc) ↔ Continuous c := by
  rw [← continuous_inflate_iff hα, inflate_descend]

/-- Inflation between quotients, with the quotient topologies, preserves and reflects continuity.
-/
@[simp]
theorem continuous_inflateOfLE_iff {P' : Subgroup Γ} [P'.Normal] {α'' : Γ ⧸ P' →* MulAut H}
    (hP : P' ≤ P) (hα'' : ∀ γ : Γ, α' γ = α'' γ) {d : CrossedCocycle α'} :
    Continuous (d.inflateOfLE hP hα'') ↔ Continuous d := by
  have hd : ⇑(d.inflateOfLE hP hα'') ∘ QuotientGroup.mk = d ∘ (QuotientGroup.mk : Γ → Γ ⧸ P) :=
    funext (inflateOfLE_apply hP hα'' d)
  rw [(QuotientGroup.isQuotientMap_mk P').continuous_iff, hd,
    ← (QuotientGroup.isQuotientMap_mk P).continuous_iff]

end Topology

end TauCeti.CrossedCocycle
