/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.ContinuousMap.Precomp

/-!
# Maps into coinduced representations, and invariants of coinduced representations

For a continuous representation `π` of `G` on `V`, Mathlib's coinduced representation
`π.coind₁` acts on `C(G, V)` by `(g • f) x = π g (f (g⁻¹ * x))`, so an invariant `f` satisfies
`π g (f x) = f (g * x)`. Evaluation at a point does not carry invariants of `π.coind₁` to
invariants of `π`, but a sum of evaluations over a transversal of a finite-index subgroup `U` does,
as soon as `f` is invariant under right translation by `U`: left multiplication by `g` permutes the
cosets of `U`, and right translation by `U` absorbs the change of representatives.

When the action map `G × V → V` is jointly continuous, Mathlib's `coindEquivCoind₁` identifies
both `π.coind₁` and the coinduction of the trivial representation on `V` with coinduction from the
trivial group. Composing the two gives the untwisting `F ↦ (x ↦ π x⁻¹ (F x))`, which turns the
action `F ↦ (x ↦ π g (F (g⁻¹ x)))` of `π.coind₁` into left translation.

For a normal subgroup `Z` whose quotient map is proper, for instance when `G` is compact and `Z`
closed, the functions in `C(G, V)` invariant under left translation by `Z` are the continuous
functions on `G ⧸ Z`. Combined with the untwisting, this gives the projection formula
`(π.coind₁)^Z ≅ C(G ⧸ Z, V)`: the untwisting is an equivalence of representations of `G ⧸ Z` from
the `Z`-invariant functions of `π.coind₁`, with their diagonal action, to the functions on `G ⧸ Z`
with left translation.

An intertwining map `f` into `σ.coind₁` is determined by its values at `1`, since equivariance
gives `f v x = σ x (f (π x⁻¹ v) 1)`. Conversely a linear map `φ : V → W`, not assumed equivariant,
spreads to the intertwining map `v ↦ (x ↦ σ x (φ (π x⁻¹ v)))` into `σ.coind₁` whose value at `1`
is `φ`, as soon as this formula is jointly continuous in `v` and `x`. This is Frobenius reciprocity
for `coind₁`, which up to the twist of the action is coinduction from the trivial subgroup; the
continuity hypothesis is why it is stated as a lift rather than as an adjunction on all of `TopRep`.
For locally constant coinduction from a subgroup of a compact group, on smooth discrete
representations, the adjunction itself is `TauCeti.smoothDiscreteResCoindAdjunction`.

## Main definitions

* `ContRepresentation.coind₁EquivTrivial`: if the action map is jointly continuous, the untwisting
  `F ↦ (x ↦ π x⁻¹ (F x))` is an equivalence of `π.coind₁` with the coinduction of the trivial
  representation on `V`.
* `ContRepresentation.continuousMapQuotientEquiv`: the `Z`-invariant functions in `C(G, V)` are
  `C(G ⧸ Z, V)`, as representations of `G ⧸ Z`.
* `ContRepresentation.invariantsCoind₁EquivQuotient`: the projection formula, identifying the
  `Z`-invariant functions of `π.coind₁` with `C(G ⧸ Z, V)` as representations of `G ⧸ Z`.
* `ContRepresentation.coind₁Lift`: the intertwining map into `σ.coind₁` spread from a linear map.

## Main results

* `ContRepresentation.mem_invariants_restrict_coind₁_trivial_iff`: a function on `G` is invariant
  under left translation by `Z` exactly when it factors through `G ⧸ Z`.
* `ContRepresentation.coind₁Lift_apply_one`: the lift of `φ` evaluates at `1` to `φ`.
* `ContIntertwiningMap.coind₁_ext`: intertwining maps into `σ.coind₁` agreeing at `1` are equal.
* `ContRepresentation.sum_apply_out_mem_invariants`: summing an invariant element of the coinduced
  representation `C(G, V)` over a transversal of a finite-index subgroup stabilizing it under right
  translation gives an invariant element of `V`.

## References

* G. Dospinescu, V. Paškūnas and B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7, proofs of Corollaries 7.7–7.8, for the projection formula.
-/

public section

namespace ContRepresentation

variable {R G V : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul R V]

/-- **Coset sums of coinduced invariants are invariant.** Let `f : C(G, V)` be invariant for the
coinduced representation `π.coind₁` and invariant under right translation by a finite-index
subgroup `U`. Then the sum of `f` over the transversal of `U` given by `Quotient.out` is invariant
for `π`. -/
theorem sum_apply_out_mem_invariants {π : ContRepresentation R G V} {f : C(G, V)}
    (hf : f ∈ π.coind₁.invariants) {U : Subgroup G} [Fintype (G ⧸ U)]
    (hU : U ≤ TauCeti.rightTranslationStabilizer f) :
    ∑ q : G ⧸ U, f q.out ∈ π.invariants := by
  intro g
  rw [map_sum]
  refine Fintype.sum_bijective (g • ·) (MulAction.bijective g) _ _ fun q => ?_
  -- invariance of `f` for `π.coind₁` moves `π g` inside: `π g (f y) = f (g * y)`
  have hπ : π g (f q.out) = f (g * q.out) := by
    simpa only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel_left]
      using DFunLike.congr_fun (hf g) (g * q.out)
  -- `f` is right `U`-invariant, so it takes the same value at `g * q.out` and at `(g • q).out`
  rw [hπ]
  exact (QuotientGroup.apply_out_smul (f := fun y ↦ f y)
    (fun y _ hu ↦ TauCeti.mem_rightTranslationStabilizer.mp (hU hu) y) g q).symm

/-- **Untwisting the coinduction.** If the action map `G × V → V` of `π` is jointly continuous,
twisting by `π` itself, `F ↦ (x ↦ π x⁻¹ (F x))`, is an equivalence of `π.coind₁`, on which `g`
acts by `F ↦ (x ↦ π g (F (g⁻¹ x)))`, with the coinduction of the trivial representation, on which
`g` acts by left translation. -/
def coind₁EquivTrivial (π : ContRepresentation R G V)
    (hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2) :
    π.coind₁.Equiv (trivial R G V).coind₁ :=
  (coindEquivCoind₁ π hπ).symm.trans (coindEquivCoind₁ (trivial R G V) (by simpa using
    continuous_snd))

variable {π : ContRepresentation R G V} {hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2}

/-- The untwisting evaluates to `π x⁻¹ (F x)` at `x`. -/
@[simp]
theorem coind₁EquivTrivial_apply_apply (F : C(G, V)) (x : G) :
    π.coind₁EquivTrivial hπ F x = π x⁻¹ (F x) := by
  rw [coind₁EquivTrivial, Equiv.trans_apply]
  simp [coindLEquivCoind₁, coindEquivCoind₁, ← ContinuousLinearEquiv.coe_symm_toLinearEquiv]

/-- The inverse of the untwisting evaluates to `π x (F x)` at `x`. -/
@[simp]
theorem coind₁EquivTrivial_symm_apply_apply (F : C(G, V)) (x : G) :
    (π.coind₁EquivTrivial hπ).symm F x = π x (F x) := by
  have h := congr($((π.coind₁EquivTrivial hπ).apply_symm_apply F) x)
  rw [coind₁EquivTrivial_apply_apply] at h
  rw [← h, apply_inv_apply]

section Quotient

variable {Z : Subgroup G} [Z.Normal]

/-- A function pulled back from `G ⧸ Z` is invariant under left translation by `Z`. -/
theorem comp_mk_mem_invariants_restrict_coind₁_trivial (f : C(G ⧸ Z, V)) :
    f.comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩ ∈
      ((trivial R G V).coind₁.restrict Z.subtype).invariants := by
  refine mem_invariants_restrict.mpr fun z hz ↦ ContinuousMap.ext fun x ↦ ?_
  simp [(QuotientGroup.eq_one_iff z).mpr hz]

/-- A function is invariant under left translation by `Z` exactly when it factors through
`G ⧸ Z`. -/
theorem mem_invariants_restrict_coind₁_trivial_iff {F : C(G, V)} :
    F ∈ ((trivial R G V).coind₁.restrict Z.subtype).invariants ↔
      Function.FactorsThrough F (QuotientGroup.mk : G → G ⧸ Z) := by
  refine ⟨fun hF a b hab ↦ ?_, fun hF ↦ mem_invariants_restrict.mpr fun z hz ↦
    ContinuousMap.ext fun x ↦ ?_⟩
  · -- `Z` is normal, so `a` and `b` in the same coset of `Z` differ on the left by `a * b⁻¹ ∈ Z`,
    -- and translating by it carries `b` to `a`
    have hz : a * b⁻¹ ∈ Z := (QuotientGroup.eq_one_iff _).mp (by simp [hab])
    simpa using congr($(mem_invariants_restrict.mp hF _ hz) a).symm
  · simpa using hF (by simp [(QuotientGroup.eq_one_iff z).mpr hz])

/-- A function invariant under left translation by `Z` factors through `G ⧸ Z`. -/
theorem factorsThrough_mk_of_mem_invariants_restrict_coind₁_trivial {F : C(G, V)}
    (hF : F ∈ ((trivial R G V).coind₁.restrict Z.subtype).invariants) :
    Function.FactorsThrough F (QuotientGroup.mk : G → G ⧸ Z) :=
  mem_invariants_restrict_coind₁_trivial_iff.mp hF

variable (R) in
/-- The functions invariant under left translation by a normal subgroup `Z` are the continuous
functions on `G ⧸ Z`, when the quotient map is proper, for instance when `G` is compact and `Z`
is closed. The equivalence is precomposition with the quotient map; it intertwines left
translation on `G ⧸ Z` with the action of `G ⧸ Z` on the `Z`-invariants of the trivial
coinduction, which is left translation. -/
noncomputable def continuousMapQuotientEquiv (hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)) :
    (trivial R (G ⧸ Z) V).coind₁.Equiv (quotientToInvariants (trivial R G V).coind₁ Z) :=
  let q : C(G, G ⧸ Z) := ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  have hsurj : Function.Surjective q := QuotientGroup.mk_surjective
  .mk
    { toFun f := ⟨f.comp q, comp_mk_mem_invariants_restrict_coind₁_trivial f⟩
      invFun F := (ContinuousMap.homeomorphFactorsThrough q hq hsurj).symm
        ⟨F, factorsThrough_mk_of_mem_invariants_restrict_coind₁_trivial F.property⟩
      map_add' f g := rfl
      map_smul' r f := rfl
      left_inv f := by
        apply ContinuousMap.ext fun y ↦ ?_
        obtain ⟨x, rfl⟩ := hsurj y
        exact ContinuousMap.homeomorphFactorsThrough_symm_apply_comp q hq hsurj _ x
      right_inv F := by
        ext x
        exact ContinuousMap.homeomorphFactorsThrough_symm_apply_comp q hq hsurj _ x
      continuous_toFun := continuous_induced_rng.2 (ContinuousMap.continuous_precomp q)
      continuous_invFun := (ContinuousMap.homeomorphFactorsThrough q hq hsurj).symm.continuous.comp
        (continuous_induced_rng.2 continuous_subtypeVal) }
    fun g ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      ext f x
      simp [q]

variable {hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)}

/-- The function on `G` attached to a function on `G ⧸ Z` is its composite with the quotient
map. -/
@[simp]
theorem coe_continuousMapQuotientEquiv_apply (f : C(G ⧸ Z, V)) (x : G) :
    ((continuousMapQuotientEquiv R hq f : C(G, V)) : G → V) x = f x :=
  (rfl)

/-- The function on `G ⧸ Z` attached to a `Z`-invariant function on `G` takes its values. -/
@[simp]
theorem continuousMapQuotientEquiv_symm_apply_mk
    (F : ((trivial R G V).coind₁.restrict Z.subtype).invariants) (x : G) :
    (continuousMapQuotientEquiv R hq).symm F (x : G ⧸ Z) = (F : C(G, V)) x := by
  have h := congrArg
    (fun F' : ((trivial R G V).coind₁.restrict Z.subtype).invariants ↦ (F' : C(G, V)) x)
    ((continuousMapQuotientEquiv R hq).apply_symm_apply F)
  rwa [coe_continuousMapQuotientEquiv_apply] at h

variable (π) in
/-- **The projection formula.** Let `Z` be a normal subgroup of `G` with proper quotient map,
and let the action map of `π` be jointly continuous. Untwisting by `π` identifies the `Z`-invariant
functions of `π.coind₁`, with the diagonal action of `G ⧸ Z`, with `C(G ⧸ Z, V)` with left
translation: `F` goes to the function `x ↦ π x⁻¹ (F x)` on `G ⧸ Z`. When `Z` acts on `V` by
scalars, these `Z`-invariants are the space `C_δ(G, V)` with the diagonal action of `π.coind₁`
(`ContRepresentation.weightSpaceCoind₁EquivQuotient`). -/
noncomputable def invariantsCoind₁EquivQuotient (hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2)
    (hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)) :
    (quotientToInvariants π.coind₁ Z).Equiv (trivial R (G ⧸ Z) V).coind₁ :=
  .mk (((π.coind₁EquivTrivial hπ).toContinuousLinearEquiv.ofSubmodules _ _ (by
      -- the untwisting intertwines the actions of `Z`, so it matches their fixed vectors
      ext F
      refine ⟨?_, fun hF ↦ ⟨(π.coind₁EquivTrivial hπ).symm F, ?_,
        (π.coind₁EquivTrivial hπ).apply_symm_apply F⟩⟩
      · rintro ⟨F, hF, rfl⟩
        refine mem_invariants_restrict.mpr fun z hz ↦ ?_
        simpa [mem_invariants_restrict.mp hF z hz] using
          congr($((π.coind₁EquivTrivial hπ).isIntertwining z) F).symm
      · refine mem_invariants_restrict.mpr fun z hz ↦ ?_
        simpa [mem_invariants_restrict.mp hF z hz, Equiv.toContinuousLinearEquiv_apply] using
          congr($((π.coind₁EquivTrivial hπ).symm.isIntertwining z) F).symm)).trans
    (continuousMapQuotientEquiv R hq).symm.toContinuousLinearEquiv) fun g ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    ext F y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    simp [Equiv.toContinuousLinearEquiv_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]

/-- The projection formula sends `F` to the function `x ↦ π x⁻¹ (F x)` on `G ⧸ Z`. -/
@[simp]
theorem invariantsCoind₁EquivQuotient_apply_mk (F : (π.coind₁.restrict Z.subtype).invariants)
    (x : G) :
    π.invariantsCoind₁EquivQuotient hπ hq F (x : G ⧸ Z) = π x⁻¹ ((F : C(G, V)) x) := by
  simp [invariantsCoind₁EquivQuotient, ContinuousLinearEquiv.trans_apply,
    Equiv.toContinuousLinearEquiv_apply]

/-- The inverse of the projection formula sends a function `f` on `G ⧸ Z` to the `Z`-invariant
function `x ↦ π x (f x)` of `π.coind₁`. -/
@[simp]
theorem coe_invariantsCoind₁EquivQuotient_symm_apply (f : C(G ⧸ Z, V)) (x : G) :
    ((π.invariantsCoind₁EquivQuotient hπ hq).symm f : C(G, V)) x = π x (f x) := by
  have h := congr($((π.invariantsCoind₁EquivQuotient hπ hq).apply_symm_apply f) (x : G ⧸ Z))
  rw [invariantsCoind₁EquivQuotient_apply_mk] at h
  rw [← h, apply_inv_apply]

end Quotient

end ContRepresentation

section Lift

variable {R G V W : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul R W]
  {π : ContRepresentation R G V} {σ : ContRepresentation R G W}

namespace ContRepresentation

/-- **Frobenius reciprocity for `coind₁`, the lift.** A linear map `φ : V → W`, not assumed to be
equivariant, spreads to the intertwining map `v ↦ (x ↦ σ x (φ (π x⁻¹ v)))` from `π` into the
coinduced representation `σ.coind₁`. The hypothesis is that this formula is jointly continuous in
`v` and `x`. The lift evaluates at `1` to `φ` (`ContRepresentation.coind₁Lift_apply_one`), and an
intertwining map into `σ.coind₁` is determined by its values at `1`
(`ContIntertwiningMap.coind₁_ext`). -/
def coind₁Lift (φ : V →ₗ[R] W) (hφ : Continuous fun p : V × G ↦ σ p.2 (φ (π p.2⁻¹ p.1))) :
    π →ⁱL σ.coind₁ where
  toFun := (ContinuousMap.mk _ hφ).curry
  map_add' v w := by ext x; simp
  map_smul' r v := by ext x; simp
  cont := (ContinuousMap.mk _ hφ).curry.continuous
  isIntertwining' g := by
    ext v x
    simp [← mul_apply_eq_comp, ← map_mul]

/-- The lift of `φ` to the coinduced representation, at a point. -/
@[simp]
theorem coind₁Lift_apply_apply (φ : V →ₗ[R] W)
    (hφ : Continuous fun p : V × G ↦ σ p.2 (φ (π p.2⁻¹ p.1))) (v : V) (x : G) :
    coind₁Lift φ hφ v x = σ x (φ (π x⁻¹ v)) :=
  (rfl)

/-- The lift of `φ` to the coinduced representation evaluates at `1` to `φ`. -/
theorem coind₁Lift_apply_one (φ : V →ₗ[R] W)
    (hφ : Continuous fun p : V × G ↦ σ p.2 (φ (π p.2⁻¹ p.1))) (v : V) :
    coind₁Lift φ hφ v 1 = φ v := by
  simp

end ContRepresentation

namespace ContIntertwiningMap

open ContRepresentation

/-- An intertwining map into a coinduced representation is recovered from its values at `1`:
`f v x = σ x (f (π x⁻¹ v) 1)`. -/
theorem coind₁_apply_apply (f : π →ⁱL σ.coind₁) (v : V) (x : G) :
    f v x = σ x (f (π x⁻¹ v) 1) := by
  rw [f.isIntertwining, ContRepresentation.coind₁_apply_apply, inv_inv, mul_one,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- **Frobenius reciprocity for `coind₁`, uniqueness.** Two intertwining maps into a coinduced
representation that agree after evaluation at `1` are equal. -/
theorem coind₁_ext {f g : π →ⁱL σ.coind₁} (h : ∀ v, f v 1 = g v 1) : f = g := by
  ext v x
  rw [toContinuousLinearMap_apply, toContinuousLinearMap_apply, coind₁_apply_apply,
    coind₁_apply_apply g, h]

end ContIntertwiningMap

end Lift
