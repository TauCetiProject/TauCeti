/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Algebra.Lie.Reductive.Basic
public import TauCeti.Algebra.Lie.Submodule.LocallyFinite

/-!
# Modules over a reductive Lie algebra with a prescribed central weight

Let `L` be a finite-dimensional reductive Lie algebra over a field `K` of characteristic zero, so
that `L = z(L) ⊕ [L, L]` (`TauCeti.centerDerivedEquiv`). A module `M` over the derived ideal
`[L, L]` together with a linear form `ζ` on the centre `z(L)` determines an `L`-module: an element
`z + d` with `z` central and `d ∈ [L, L]` acts by `ζ z + d`. This file builds that module on the
type synonym `TauCeti.WithCentralWeight ζ M`.

The construction reverses restriction to the derived ideal. Its `L`-submodules are exactly the
`[L, L]`-submodules of `M` (`TauCeti.WithCentralWeight.lieSubmoduleOrderIso`), since the centre acts
by scalars; in particular it is irreducible over `L` exactly when `M` is irreducible over `[L, L]`
(`TauCeti.WithCentralWeight.isIrreducible_iff`). A map of `[L, L]`-modules into an `L`-module on
whose image the centre acts through `ζ` is a map of `L`-modules
(`TauCeti.WithCentralWeight.lift`).

This is how highest weight theory reaches a reductive Lie algebra such as `gl n`: the Verma modules
and their irreducible quotients over the semisimple derived ideal, with the centre acting through a
central weight, are the corresponding modules over `L`.

Through the projection `TauCeti.derivedSeriesProj` onto `[L, L]` along the centre, a subalgebra
`S` of `[L, L]` determines the subalgebra `z(L) ⊕ S` of `L`. The weight vectors and the locally
finite vectors of `WithCentralWeight ζ M` for `z(L) ⊕ S` are those of `M` for `S`, since the
centre acts by scalars.

## Main definitions

* `TauCeti.centralWeightRepresentation ζ`: the action of `L` on an `[L, L]`-module in which the
  centre acts through `ζ`.
* `TauCeti.WithCentralWeight ζ M`: an `[L, L]`-module `M` regarded as an `L`-module with central
  weight `ζ`, and `TauCeti.WithCentralWeight.of` the identification of `M` with it.
* `TauCeti.WithCentralWeight.lieSubmoduleOrderIso`: its `L`-submodules are the `[L, L]`-submodules
  of `M`.
* `TauCeti.WithCentralWeight.lift`: the `L`-module map induced by an `[L, L]`-module map on whose
  image the centre acts through `ζ`; such maps are determined on `TauCeti.WithCentralWeight.of`
  (`TauCeti.WithCentralWeight.hom_ext`). For a cyclic `M`, it suffices that the centre acts
  through `ζ` on the image of a generator (`TauCeti.lie_center_apply_eq_smul_of_lieSpan_eq_top`).

## Main results

* `TauCeti.WithCentralWeight.exists_finset_lieSpan_eq_top_iff`: `WithCentralWeight ζ M` is
  finitely generated over `L` exactly when `M` is finitely generated over `[L, L]`.
* `TauCeti.WithCentralWeight.of_mem_weightSpace` and
  `TauCeti.WithCentralWeight.mem_weightSpace_of_of_mem_weightSpace`: the weight vectors of
  `WithCentralWeight ζ M` for `z(L) ⊕ S` are the weight vectors of `M` for `S`, with the weight
  extended by `ζ` on the centre; `TauCeti.WithCentralWeight.iSup_weightSpace_eq_top_iff`: one is
  the sum of its weight spaces exactly when the other is.
* `TauCeti.WithCentralWeight.locallyFiniteSubmodule_comap_derivedSeriesProj`: the vectors of
  `WithCentralWeight ζ M` that are locally finite for `z(L) ⊕ T` are those of `M` for `T`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §19.1.
* S. Orlik and M. Strauch, *On Jordan–Hölder series of some locally analytic representations*,
  J. Amer. Math. Soc. 28 (2015), §2.5.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

universe u v w w'

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule (derivedSeries K L 1) M]
  [LieModule K (derivedSeries K L 1) M]

section Representation

attribute [local instance 100] LieRing.ofAssociativeRing

variable (M) (ζ : Module.Dual K (center K L))

/-- The action of a reductive Lie algebra `L` on a module `M` over its derived ideal in which the
centre acts through the central weight `ζ`: through the splitting `L ≃ z(L) × [L, L]`, the element
`z + d` acts by `ζ z • 1 + d`. -/
noncomputable def centralWeightRepresentation : L →ₗ⁅K⁆ Module.End K M where
  toFun x := ζ (centerDerivedEquiv K L x).1 • 1 +
    toEnd K (derivedSeries K L 1) M (centerDerivedEquiv K L x).2
  map_add' x y := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, RingHom.id_apply,
      smul_add]
  map_lie' {x y} := by
    -- The bracket of two central elements vanishes, and scalars commute with every operator.
    have hz : ⁅(centerDerivedEquiv K L x).1, (centerDerivedEquiv K L y).1⁆ = 0 := by
      ext
      exact (centerDerivedEquiv K L y).1.property _
    rw [LieEquiv.map_lie, LieAlgebra.Prod.bracket_apply]
    dsimp only
    rw [hz, map_zero, zero_smul, zero_add, LieHom.map_lie]
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul, mul_comm (ζ (centerDerivedEquiv K L x).1)]
    abel

/-- An element of `L` acts through its central component by `ζ` and through its component in the
derived ideal by the given action. -/
@[simp]
theorem centralWeightRepresentation_apply (x : L) (m : M) :
    centralWeightRepresentation M ζ x m =
      ζ (centerDerivedEquiv K L x).1 • m + ⁅(centerDerivedEquiv K L x).2, m⁆ :=
  (rfl)

/-- A central element acts through the central weight. -/
theorem centralWeightRepresentation_center (z : center K L) (m : M) :
    centralWeightRepresentation M ζ z m = ζ z • m := by
  simp

/-- An element of the derived ideal acts through the given action. -/
theorem centralWeightRepresentation_derivedSeries (d : derivedSeries K L 1) (m : M) :
    centralWeightRepresentation M ζ d m = ⁅d, m⁆ := by
  simp

end Representation

/-- A module `M` over the derived ideal of a reductive Lie algebra `L`, regarded as an `L`-module
in which the centre acts through the central weight `ζ`
(`TauCeti.centralWeightRepresentation`). -/
@[expose]
def WithCentralWeight (_ζ : Module.Dual K (center K L)) (M : Type w) : Type w :=
  M

namespace WithCentralWeight

variable (ζ : Module.Dual K (center K L))

instance : AddCommGroup (WithCentralWeight ζ M) :=
  inferInstanceAs (AddCommGroup M)

instance : Module K (WithCentralWeight ζ M) :=
  inferInstanceAs (Module K M)

attribute [local instance 100] LieRing.ofAssociativeRing in
noncomputable instance : LieRingModule L (WithCentralWeight ζ M) :=
  LieRingModule.compLieHom M (centralWeightRepresentation M ζ)

attribute [local instance 100] LieRing.ofAssociativeRing in
instance : LieModule K L (WithCentralWeight ζ M) :=
  LieModule.compLieHom M (centralWeightRepresentation M ζ)

/-- The identification of `M` with `WithCentralWeight ζ M`. -/
def of : M ≃ₗ[K] WithCentralWeight ζ M :=
  LinearEquiv.refl K M

/-- `L` acts on `WithCentralWeight ζ M` through `TauCeti.centralWeightRepresentation`. -/
theorem lie_of (x : L) (m : M) :
    ⁅x, of ζ m⁆ = of ζ (centralWeightRepresentation M ζ x m) :=
  (rfl)

/-- An element `x` of `L` acts on `WithCentralWeight ζ M` by `ζ` on its central component and
through its projection `TauCeti.derivedSeriesProj K L x` onto the derived ideal. -/
theorem lie_of_eq_derivedSeriesProj (x : L) (m : M) :
    ⁅x, of ζ m⁆ = of ζ (ζ (centerDerivedEquiv K L x).1 • m + ⁅derivedSeriesProj K L x, m⁆) := by
  rw [lie_of, centralWeightRepresentation_apply, derivedSeriesProj_apply]

/-- The centre acts on `WithCentralWeight ζ M` through the central weight `ζ`. -/
theorem lie_of_center (z : center K L) (m : M) : ⁅(z : L), of ζ m⁆ = ζ z • of ζ m := by
  rw [lie_of, centralWeightRepresentation_center, map_smul]

/-- The derived ideal acts on `WithCentralWeight ζ M` through its action on `M`. -/
@[simp]
theorem lie_of_derivedSeries (d : derivedSeries K L 1) (m : M) :
    ⁅(d : L), of ζ m⁆ = of ζ ⁅d, m⁆ := by
  rw [lie_of, centralWeightRepresentation_derivedSeries]

/-- The centre acts on every vector of `WithCentralWeight ζ M` through the central weight. -/
@[simp]
theorem lie_center (z : center K L) (m : WithCentralWeight ζ M) : ⁅(z : L), m⁆ = ζ z • m := by
  obtain ⟨m, rfl⟩ := (of ζ).surjective m
  exact lie_of_center ζ z m

/-! ### Submodules -/

/-- **The `L`-submodules of `WithCentralWeight ζ M` are the `[L, L]`-submodules of `M`**, through
`TauCeti.WithCentralWeight.of`: the centre acts by scalars, and the centre and the derived ideal
span `L`. -/
def lieSubmoduleOrderIso :
    LieSubmodule K (derivedSeries K L 1) M ≃o LieSubmodule K L (WithCentralWeight ζ M) where
  toFun N :=
    { (N : Submodule K M).map (of (M := M) ζ).toLinearMap with
      lie_mem := by
        rintro x _ ⟨m, hm, rfl⟩
        rw [LinearEquiv.coe_toLinearMap, lie_of, centralWeightRepresentation_apply]
        exact ⟨_, N.add_mem (N.smul_mem _ hm) (N.lie_mem hm), rfl⟩ }
  invFun P :=
    { (P : Submodule K (WithCentralWeight ζ M)).comap (of (M := M) ζ).toLinearMap with
      lie_mem := by
        intro d m hm
        -- Membership in the preimage under `of ζ` is membership of the image, by definition of
        -- `Submodule.comap`.
        change of ζ ⁅d, m⁆ ∈ P
        rw [← lie_of_derivedSeries]
        exact P.lie_mem hm }
  left_inv N := by
    ext m
    simp
  right_inv P := by
    ext w
    simp
  map_rel_iff' {N N'} := by
    refine ⟨fun h m hm ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, hm', hmm'⟩ := h ⟨m, hm, rfl⟩
      rwa [(of ζ).injective hmm'] at hm'
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨m, h hm, rfl⟩

@[simp]
theorem of_mem_lieSubmoduleOrderIso_iff {N : LieSubmodule K (derivedSeries K L 1) M} {m : M} :
    of ζ m ∈ lieSubmoduleOrderIso ζ N ↔ m ∈ N :=
  ⟨fun ⟨_, hm', h⟩ ↦ (of ζ).injective h ▸ hm', fun hm ↦ ⟨m, hm, rfl⟩⟩

@[simp]
theorem mem_lieSubmoduleOrderIso_symm_iff {P : LieSubmodule K L (WithCentralWeight ζ M)} {m : M} :
    m ∈ (lieSubmoduleOrderIso ζ).symm P ↔ of ζ m ∈ P :=
  Iff.rfl

/-- The `L`-submodule generated by a set is the image of the `[L, L]`-submodule it generates. -/
theorem lieSubmoduleOrderIso_lieSpan (s : Set M) :
    lieSubmoduleOrderIso ζ (LieSubmodule.lieSpan K (derivedSeries K L 1) s) =
      LieSubmodule.lieSpan K L (of ζ '' s) := by
  refine le_antisymm ((OrderIso.le_symm_apply _).mp ?_) ?_
  · rw [LieSubmodule.lieSpan_le]
    intro m hm
    exact (mem_lieSubmoduleOrderIso_symm_iff ζ).mpr
      (LieSubmodule.subset_lieSpan (Set.mem_image_of_mem _ hm))
  · rw [LieSubmodule.lieSpan_le]
    rintro _ ⟨m, hm, rfl⟩
    exact (of_mem_lieSubmoduleOrderIso_iff ζ).mpr (LieSubmodule.subset_lieSpan hm)

/-- A vector generates `WithCentralWeight ζ M` over `L` exactly when it generates `M` over the
derived ideal. -/
theorem lieSpan_of_eq_top_iff {m : M} :
    LieSubmodule.lieSpan K L {of ζ m} = ⊤ ↔
      LieSubmodule.lieSpan K (derivedSeries K L 1) {m} = ⊤ := by
  rw [← Set.image_singleton, ← lieSubmoduleOrderIso_lieSpan, map_eq_top_iff]

/-- **`WithCentralWeight ζ M` is finitely generated over `L` exactly when `M` is finitely generated
over the derived ideal.** -/
theorem exists_finset_lieSpan_eq_top_iff :
    (∃ s : Finset (WithCentralWeight ζ M),
        LieSubmodule.lieSpan K L (s : Set (WithCentralWeight ζ M)) = ⊤) ↔
      ∃ s : Finset M, LieSubmodule.lieSpan K (derivedSeries K L 1) (s : Set M) = ⊤ := by
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.map (of ζ).symm.toEquiv.toEmbedding, ?_⟩,
    fun ⟨s, hs⟩ ↦ ⟨s.map (of ζ).toEquiv.toEmbedding, ?_⟩⟩
  · rw [← map_eq_top_iff (lieSubmoduleOrderIso ζ), lieSubmoduleOrderIso_lieSpan, ← hs,
      Finset.coe_map, ← Set.image_comp]
    simp
  · rw [Finset.coe_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv,
      ← lieSubmoduleOrderIso_lieSpan, hs, map_top]

/-- **`WithCentralWeight ζ M` is irreducible over `L` exactly when `M` is irreducible over the
derived ideal.** -/
theorem isIrreducible_iff :
    LieModule.IsIrreducible K L (WithCentralWeight ζ M) ↔
      LieModule.IsIrreducible K (derivedSeries K L 1) M :=
  (lieSubmoduleOrderIso ζ).isSimpleOrder_iff.symm

instance [LieModule.IsIrreducible K (derivedSeries K L 1) M] :
    LieModule.IsIrreducible K L (WithCentralWeight ζ M) :=
  (isIrreducible_iff ζ).mpr ‹_›

/-! ### Weight vectors -/

section Subalgebra

variable {S T : LieSubalgebra K (derivedSeries K L 1)}

/-- **Weight vectors of `M` are weight vectors of `WithCentralWeight ζ M`.** A weight vector of
weight `ψ` for `S` is a weight vector for `z(L) ⊕ S`, of weight `ζ` on the centre and `ψ` on
`S`. -/
theorem of_mem_weightSpace {ψ : S → K} {m : M} (hm : m ∈ weightSpace M ψ) :
    of ζ m ∈ weightSpace (WithCentralWeight ζ M)
      fun x : S.comap (derivedSeriesProj K L) ↦
        ζ (centerDerivedEquiv K L x).1 + ψ ⟨derivedSeriesProj K L x, x.property⟩ := by
  rw [mem_weightSpace] at hm ⊢
  intro x
  have hx : ⁅derivedSeriesProj K L x, m⁆ = ψ ⟨derivedSeriesProj K L x, x.property⟩ • m :=
    hm ⟨_, x.property⟩
  rw [LieSubalgebra.coe_bracket_of_module, lie_of_eq_derivedSeriesProj, hx, add_smul, map_add,
    map_smul, map_smul]

/-- **Weight vectors of `WithCentralWeight ζ M` are weight vectors of `M`.** A weight vector of
weight `χ` for `z(L) ⊕ S` is a weight vector for `S`, of the restriction of `χ` to `S`. -/
theorem mem_weightSpace_of_of_mem_weightSpace {χ : S.comap (derivedSeriesProj K L) → K} {m : M}
    (hm : of ζ m ∈ weightSpace (WithCentralWeight ζ M) χ) :
    m ∈ weightSpace M fun s : S ↦ χ ⟨s, coe_mem_comap_derivedSeriesProj_iff.2 s.property⟩ := by
  rw [mem_weightSpace] at hm ⊢
  intro s
  have hs : ⁅((s : derivedSeries K L 1) : L), of ζ m⁆ = _ :=
    hm ⟨s, coe_mem_comap_derivedSeriesProj_iff.2 s.property⟩
  rw [lie_of_derivedSeries, ← map_smul] at hs
  rw [LieSubalgebra.coe_bracket_of_module]
  exact (of ζ).injective hs

/-- **`WithCentralWeight ζ M` is the sum of its weight spaces for `z(L) ⊕ S` exactly when `M` is
the sum of its weight spaces for `S`.** -/
theorem iSup_weightSpace_eq_top_iff :
    ⨆ χ : S.comap (derivedSeriesProj K L) → K, weightSpace (WithCentralWeight ζ M) χ = ⊤ ↔
      ⨆ ψ : S → K, weightSpace M ψ = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.2 fun m _ ↦ ?_, fun h ↦ eq_top_iff.2 fun w _ ↦ ?_⟩
  · rw [← (of ζ).symm_apply_apply m]
    exact LieSubmodule.iSup_induction _
      (motive := fun w ↦ (of ζ).symm w ∈ ⨆ ψ : S → K, weightSpace M ψ)
      (h ▸ LieSubmodule.mem_top (of ζ m))
      (fun χ w hw ↦ by
        obtain ⟨m, rfl⟩ := (of ζ).surjective w
        rw [LinearEquiv.symm_apply_apply]
        exact LieSubmodule.mem_iSup_of_mem _ (mem_weightSpace_of_of_mem_weightSpace ζ hw))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
  · obtain ⟨m, rfl⟩ := (of ζ).surjective w
    exact LieSubmodule.iSup_induction _
      (motive := fun m ↦ of ζ m ∈ ⨆ χ : S.comap (derivedSeriesProj K L) → K,
        weightSpace (WithCentralWeight ζ M) χ)
      (h ▸ LieSubmodule.mem_top m)
      (fun ψ m hm ↦ LieSubmodule.mem_iSup_of_mem _ (of_mem_weightSpace ζ hm))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)

/-! ### Locally finite vectors -/

/-- **A vector of `WithCentralWeight ζ M` is locally finite for `z(L) ⊕ T` exactly when it is
locally finite in `M` for `T`**: the centre acts by scalars, so a subspace is stable under
`z(L) ⊕ T` exactly when it is stable under `T`. -/
theorem of_mem_locallyFiniteSubmodule_iff {m : M} :
    of ζ m ∈ locallyFiniteSubmodule K (WithCentralWeight ζ M)
        (T.comap (derivedSeriesProj K L) : Set L) ↔
      m ∈ locallyFiniteSubmodule K M (T : Set (derivedSeries K L 1)) := by
  simp only [mem_locallyFiniteSubmodule]
  constructor
  · rintro ⟨N, hfg, hst, hm⟩
    refine ⟨N.comap (of ζ).toLinearMap, ?_, fun t ht u hu ↦ ?_, hm⟩
    · exact Submodule.fg_of_fg_map_injective _ (of ζ).injective
        (hfg.of_le (Submodule.map_comap_le _ _))
    · have := hst t (coe_mem_comap_derivedSeriesProj_iff.2 ht) (of ζ u) hu
      rwa [lie_of_derivedSeries] at this
  · rintro ⟨N, hfg, hst, hm⟩
    refine ⟨N.map (of ζ).toLinearMap, hfg.map _, fun x hx _ ⟨u, hu, hxu⟩ ↦ ?_, ⟨m, hm, rfl⟩⟩
    subst hxu
    rw [LinearEquiv.coe_toLinearMap, lie_of_eq_derivedSeriesProj]
    exact ⟨_, N.add_mem (N.smul_mem _ hu) (hst _ hx u hu), rfl⟩

/-- **The locally finite vectors of `WithCentralWeight ζ M` for `z(L) ⊕ T` are those of `M` for
`T`.** -/
theorem locallyFiniteSubmodule_comap_derivedSeriesProj :
    locallyFiniteSubmodule K (WithCentralWeight ζ M) (T.comap (derivedSeriesProj K L) : Set L) =
      lieSubmoduleOrderIso ζ (locallyFiniteSubmodule K M (T : Set (derivedSeries K L 1))) := by
  ext w
  obtain ⟨m, rfl⟩ := (of ζ).surjective w
  rw [of_mem_lieSubmoduleOrderIso_iff, of_mem_locallyFiniteSubmodule_iff]

end Subalgebra

/-! ### Maps out of `WithCentralWeight ζ M` -/

variable {N : Type w'} [AddCommGroup N] [Module K N] [LieRingModule L N]

/-- **Maps out of `WithCentralWeight ζ M`.** A map of `[L, L]`-modules from `M` to an `L`-module
`N`, on whose image the centre acts through `ζ`, is a map of `L`-modules from
`WithCentralWeight ζ M`. -/
def lift (f : M →ₗ⁅K,derivedSeries K L 1⁆ N)
    (hf : ∀ (z : center K L) (m : M), ⁅(z : L), f m⁆ = ζ z • f m) :
    WithCentralWeight ζ M →ₗ⁅K,L⁆ N where
  __ := (f : M →ₗ[K] N).comp (of (M := M) ζ).symm.toLinearMap
  map_lie' {x w} := by
    refine map_lie_of_forall_center_of_forall_derivedSeries K L _ (fun z hz w ↦ ?_)
      (fun d hd w ↦ ?_) x w
    all_goals
      obtain ⟨m, rfl⟩ := (of ζ).surjective w
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        LieModuleHom.coe_toLinearMap]
    · rw [lie_of_center ζ ⟨z, hz⟩, map_smul, LinearEquiv.symm_apply_apply, map_smul, hf ⟨z, hz⟩]
    · rw [lie_of_derivedSeries ζ ⟨d, hd⟩, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, LieModuleHom.map_lie, LieIdeal.coe_bracket_of_module]

@[simp]
theorem lift_of (f : M →ₗ⁅K,derivedSeries K L 1⁆ N)
    (hf : ∀ (z : center K L) (m : M), ⁅(z : L), f m⁆ = ζ z • f m) (m : M) :
    lift ζ f hf (of ζ m) = f m :=
  (rfl)

variable {ζ} in
/-- Maps of `L`-modules out of `WithCentralWeight ζ M` are determined by their values on
`TauCeti.WithCentralWeight.of`. -/
@[ext]
theorem hom_ext {f g : WithCentralWeight ζ M →ₗ⁅K,L⁆ N} (h : ∀ m : M, f (of ζ m) = g (of ζ m)) :
    f = g :=
  LieModuleHom.ext fun w ↦ by
    obtain ⟨m, rfl⟩ := (of ζ).surjective w
    exact h m

variable {M' : Type w'} [AddCommGroup M'] [Module K M'] [LieRingModule (derivedSeries K L 1) M']
  [LieModule K (derivedSeries K L 1) M']

/-- A map of `[L, L]`-modules is a map of `L`-modules between the modules with central weight
`ζ`. -/
def map (f : M →ₗ⁅K,derivedSeries K L 1⁆ M') :
    WithCentralWeight ζ M →ₗ⁅K,L⁆ WithCentralWeight ζ M' where
  __ := (of (M := M') ζ).toLinearMap.comp ((f : M →ₗ[K] M').comp (of (M := M) ζ).symm.toLinearMap)
  map_lie' {x w} := by
    obtain ⟨m, rfl⟩ := (of ζ).surjective w
    simp [lie_of]

@[simp]
theorem map_of (f : M →ₗ⁅K,derivedSeries K L 1⁆ M') (m : M) :
    map ζ f (of ζ m) = of ζ (f m) :=
  (rfl)

/-- The kernel of `TauCeti.WithCentralWeight.map ζ f` is the kernel of `f`. -/
@[simp]
theorem ker_map (f : M →ₗ⁅K,derivedSeries K L 1⁆ M') :
    (map ζ f).ker = lieSubmoduleOrderIso ζ f.ker := by
  ext w
  obtain ⟨m, rfl⟩ := (of ζ).surjective w
  simp

/-- `TauCeti.WithCentralWeight.map ζ f` is surjective when `f` is. -/
theorem map_surjective {f : M →ₗ⁅K,derivedSeries K L 1⁆ M'} (hf : Function.Surjective f) :
    Function.Surjective (map ζ f) := by
  intro w
  obtain ⟨m', rfl⟩ := (of ζ).surjective w
  obtain ⟨m, rfl⟩ := hf m'
  exact ⟨of ζ m, map_of ζ f m⟩

end WithCentralWeight

end TauCeti
