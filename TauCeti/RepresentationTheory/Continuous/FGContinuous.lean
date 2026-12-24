/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Module.FGContinuous.Hom
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# FG-continuous representations

Let `R` be a topological ring such as `ℤ_ℓ`, let `Λ` be an `R`-algebra and let `W` be a topological
group. This file studies the `Λ`-linear representations `ρ` of `W` on a module `M` that are
continuous in the sense of Fargues and Scholze: on every compact subset of `W`, the function
`g ↦ ρ g` takes values in a finitely generated `R`-submodule of `End_Λ(M)`, and it is continuous for
the `R`-module topology of that submodule. Neither `Λ` nor `M` has a topology.

For finitely generated `M` over a noetherian profinite ring `R`, this says that `W` acts on `M` by a
homomorphism of condensed groups, where the automorphisms of `M` have the relatively discrete
structure: for every compact space `S` over `W`, the action is a `Λ_S`-linear endomorphism of the
FG-continuous functions `S → M` (`Representation.isFGContinuous_iff_exists_linearMap`). Here `Λ_S`
is the ring of FG-continuous functions `S → Λ`.

The condition lies between smoothness and continuity. A smooth representation on a finitely
generated module is FG-continuous, and the converse holds when `R = ℤ_ℓ` and every element of `M` is
killed by a power of `ℓ`. When `M` is finitely generated over `ℤ_ℓ`, or a finite-dimensional vector
space over `ℚ_ℓ`, the FG-continuous representations are the `ℓ`-adically continuous ones, and an
open subgroup need not act trivially.

## Main definitions

* `Representation.IsFGContinuous R ρ`: the representation `ρ` is FG-continuous over `R`.
* `Representation.IsFGContinuous.actionHom`: for a compact space `S`, the action of the group of
  continuous maps `S → W` on the FG-continuous functions `S → M`.

## Main results

* `Representation.isFGContinuous_comp_iff_of_isOpenEmbedding`: FG-continuity can be tested on an
  open subgroup.
* `Representation.isFGContinuous_iff_forall_apply`: for finitely generated `M`, over a noetherian
  profinite ring, FG-continuity can be tested on orbit maps.
* `Representation.isFGContinuous_iff_exists_linearMap`: the description as a homomorphism of
  condensed groups.
* `Representation.IsFGContinuous.of_injective`, `Representation.IsFGContinuous.of_surjective`:
  FG-continuity passes to subrepresentations and quotients.
  Equivalent representations are FG-continuous together (`Representation.Equiv.isFGContinuous_iff`).
* `Representation.IsFGContinuous.prod`, `Representation.IsFGContinuous.tprod`,
  `Representation.IsFGContinuous.baseChange`: products, tensor products and extension of scalars.
* `Representation.isFGContinuous_iff_forall_continuous`,
  `Representation.isFGContinuous_iff_forall_continuous_of_isOpen`: comparison with continuity.
* `Representation.IsSmooth.isFGContinuous`,
  `Representation.isFGContinuous_iff_isSmooth_of_isOpen_torsionOf`: comparison with smoothness.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1 and
  §IX.1.
-/

public section

open Topology TauCeti
open scoped TensorProduct

namespace Representation

/-! ### The definition -/

section Defs

variable (R : Type*) {Λ W M : Type*} [Semiring R] [TopologicalSpace R] [Semiring Λ] [Monoid W]
  [TopologicalSpace W] [AddCommMonoid M] [Module Λ M] [Module R M] [SMulCommClass Λ R M]

/-- A representation `ρ` of `W` on a `Λ`-module `M` is *FG-continuous* over `R` if, on every compact
subset of `W`, the function `g ↦ ρ g` is FG-continuous: its values lie in a finitely generated
`R`-submodule of `End_Λ(M)`, and it is continuous for the `R`-module topology of that submodule. If
`W` is totally disconnected and Hausdorff, its compact subsets are its profinite subsets. -/
@[mk_iff]
class IsFGContinuous (ρ : Representation Λ W M) : Prop where
  fgContinuous_restrict (C : Set W) (hC : IsCompact C) : FGContinuous R fun g : C ↦ ρ g

variable {R} {ρ : Representation Λ W M}

/-- An FG-continuous representation gives FG-continuous functions on all compact spaces over the
group. -/
theorem IsFGContinuous.comp_continuous (hρ : IsFGContinuous R ρ) {S : Type*} [TopologicalSpace S]
    [CompactSpace S] {π : S → W} (hπ : Continuous π) : FGContinuous R fun s ↦ ρ (π s) :=
  (hρ.fgContinuous_restrict _ (isCompact_range hπ)).comp hπ.rangeFactorization

/-- For a compact group, FG-continuity is a condition on the function `g ↦ ρ g` itself. -/
theorem isFGContinuous_iff_of_compactSpace [CompactSpace W] :
    IsFGContinuous R ρ ↔ FGContinuous R fun g ↦ ρ g :=
  ⟨fun hρ ↦ hρ.comp_continuous continuous_id,
    fun hρ ↦ ⟨fun _ _ ↦ hρ.comp continuous_subtypeVal⟩⟩

/-- The restriction of an FG-continuous representation along a continuous homomorphism is
FG-continuous. -/
theorem IsFGContinuous.comp (hρ : IsFGContinuous R ρ) {H : Type*} [Monoid H] [TopologicalSpace H]
    {φ : H →* W} (hφ : Continuous φ) : IsFGContinuous R (ρ.comp φ) :=
  ⟨fun _ hC ↦
    have := isCompact_iff_compactSpace.1 hC
    hρ.comp_continuous (hφ.comp continuous_subtypeVal)⟩

/-- A trivial representation is FG-continuous. -/
instance IsFGContinuous.of_isTrivial [ρ.IsTrivial] : IsFGContinuous R ρ :=
  ⟨fun _ _ ↦ by simpa only [isTrivial_def] using .const _⟩

/-- The product of two FG-continuous representations is FG-continuous. -/
instance IsFGContinuous.prod {N : Type*} [AddCommMonoid N] [Module Λ N] [Module R N]
    [SMulCommClass Λ R N] {σ : Representation Λ W N} [hρ : IsFGContinuous R ρ]
    [hσ : IsFGContinuous R σ] : IsFGContinuous R (ρ.prod σ) where
  fgContinuous_restrict C hC := by
    -- The product is the sum of the images of the two factors under linear maps.
    let φ := LinearMap.prodMapLinear Λ M N M N R
    have h (g : W) :
        ρ.prod σ g = φ (LinearMap.inl R _ _ (ρ g)) + φ (LinearMap.inr R _ _ (σ g)) := by
      ext <;> simp [φ]
    simpa only [h] using (((hρ.fgContinuous_restrict C hC).map (.inl R _ _)).map φ).add
      (((hσ.fgContinuous_restrict C hC).map (.inr R _ _)).map φ)

end Defs

/-! ### Equivalences and restriction to an open subgroup -/

section Tower

variable {R Λ W M : Type*} [Semiring R] [TopologicalSpace R] [Semiring Λ] [SMul R Λ]
  [TopologicalSpace W] [AddCommMonoid M] [Module R M] [Module Λ M] [IsScalarTower R Λ M]
  [SMulCommClass Λ R M]

/-- A representation that is equivalent to an FG-continuous one is FG-continuous. -/
theorem IsFGContinuous.of_equiv [Monoid W] {N : Type*} [AddCommMonoid N] [Module R N] [Module Λ N]
    [IsScalarTower R Λ N] [SMulCommClass Λ R N] {ρ : Representation Λ W M}
    {σ : Representation Λ W N} (hρ : IsFGContinuous R ρ) (e : ρ.Equiv σ) : IsFGContinuous R σ where
  fgContinuous_restrict C hC := by
    have h (g : W) : σ g = (e.toLinearMap ∘ₗ ρ g) ∘ₗ e.symm.toLinearMap := by
      ext n
      simpa using (e.toIntertwiningMap.isIntertwining _ _ g (e.symm n)).symm
    simpa [h, LinearMap.lcomp_apply'] using ((hρ.fgContinuous_restrict C hC).map
      (.compRight R e.toLinearMap)).map (.lcomp R N e.symm.toLinearMap)

/-- Equivalent representations are FG-continuous together. -/
theorem Equiv.isFGContinuous_iff [Monoid W] {N : Type*} [AddCommMonoid N] [Module R N] [Module Λ N]
    [IsScalarTower R Λ N] [SMulCommClass Λ R N] {ρ : Representation Λ W M}
    {σ : Representation Λ W N} (e : ρ.Equiv σ) : IsFGContinuous R ρ ↔ IsFGContinuous R σ :=
  ⟨fun hρ ↦ hρ.of_equiv e, fun hσ ↦ hσ.of_equiv e.symm⟩

/-- FG-continuity can be tested on an open subgroup, because a compact subset of the group meets
only finitely many cosets of the subgroup. -/
theorem isFGContinuous_comp_iff_of_isOpenEmbedding [Group W] [SeparatelyContinuousMul W]
    {ρ : Representation Λ W M} {H : Type*} [Group H] [TopologicalSpace H] {φ : H →* W}
    (hφ : IsOpenEmbedding φ) :
    IsFGContinuous R (ρ.comp φ) ↔ IsFGContinuous R ρ := by
  refine ⟨fun hρ ↦ ⟨fun C hC ↦ ?_⟩, fun hρ ↦ hρ.comp hφ.continuous⟩
  have := isCompact_iff_compactSpace.1 hC
  let V (g : W) : Set C := {x | g⁻¹ * x ∈ Set.range φ}
  have hVo (g : W) : IsOpen (V g) := hφ.isOpen_range.preimage (by fun_prop)
  have hVc (g : W) : IsClosed (V g) := by
    refine IsClosed.preimage (by fun_prop : Continuous fun x : C ↦ g⁻¹ * (x : W)) ?_
    exact MonoidHom.coe_range φ ▸ Subgroup.isClosed_of_isOpen _ hφ.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo fun x _ ↦
    Set.mem_iUnion.2 ⟨x, 1, by simp⟩
  refine .of_iUnion_isOpen (U := fun g : t ↦ V g) (fun g ↦ hVo g)
    (Set.eq_univ_of_univ_subset (by simpa [Set.iUnion_subtype] using ht)) fun g ↦ ?_
  have := (hVc g).isClosedEmbedding_subtypeVal.compactSpace
  -- On `C ∩ g φ(H)` the action of `x = g φ(h)` is `ρ g ∘ ρ (φ h)`, and `h` depends continuously
  -- on `x`.
  choose h hh using fun x : V g ↦ x.property
  have hc : Continuous h := hφ.isEmbedding.continuous_iff.2 <| by
    simpa only [Function.comp_def, hh] using (by fun_prop : Continuous fun x : V g ↦ (g : W)⁻¹ * x)
  have hx (x : V g) : ρ x = ρ g ∘ₗ ρ.comp φ (h x) := by
    rw [MonoidHom.comp_apply, hh, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel_left]
  simpa [hx] using (hρ.comp_continuous hc).map (.compRight R (ρ g))

end Tower

/-! ### The action on FG-continuous functions, orbit maps and intertwining maps -/

section Finite

variable {R Λ W M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Ring Λ]
  [Algebra R Λ] [Monoid W] [TopologicalSpace W] [AddCommGroup M] [Module R M] [Module Λ M]
  [IsScalarTower R Λ M] {ρ : Representation Λ W M}

/-- For compact `S`, the group of continuous maps `S → W` acts on the FG-continuous functions
`S → M` by `(π m) s = ρ (π s) (m s)`. -/
def IsFGContinuous.actionHom [ContinuousMul W] (hρ : IsFGContinuous R ρ) (S : Type*)
    [TopologicalSpace S] [CompactSpace S] :
    C(S, W) →* Module.End (fgContinuousSubalgebra R S Λ) (fgContinuousSubmodule R S M) where
  toFun π := fgContinuousHomToLinearMap R S Λ M M
    ⟨fun s ↦ ρ (π s), mem_fgContinuousSubmodule.2 (hρ.comp_continuous π.continuous)⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp]
theorem IsFGContinuous.actionHom_apply_apply [ContinuousMul W] (hρ : IsFGContinuous R ρ)
    {S : Type*} [TopologicalSpace S] [CompactSpace S] (π : C(S, W))
    (m : fgContinuousSubmodule R S M) (s : S) :
    (hρ.actionHom S π m : S → M) s = ρ (π s) ((m : S → M) s) := by
  simp [actionHom]

/-- The action of the continuous maps `S → W` is natural in `S`. -/
theorem IsFGContinuous.fgContinuousSubmoduleComap_actionHom [ContinuousMul W]
    (hρ : IsFGContinuous R ρ) {S T : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace T] [CompactSpace T] (θ : C(T, S)) (π : C(S, W))
    (m : fgContinuousSubmodule R S M) :
    fgContinuousSubmoduleComap R M θ (hρ.actionHom S π m) =
      hρ.actionHom T (π.comp θ) (fgContinuousSubmoduleComap R M θ m) := by
  ext; simp

variable [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R]

/-- Over a noetherian profinite ring, FG-continuity of a representation on a finitely generated
module can be tested on orbit maps. -/
theorem isFGContinuous_iff_forall_apply [Module.Finite Λ M] :
    IsFGContinuous R ρ ↔
      ∀ m, ∀ C : Set W, IsCompact C → FGContinuous R fun g : C ↦ ρ g m := by
  simp_rw [isFGContinuous_iff, fgContinuous_linearMap_iff]
  exact ⟨fun h m C hC ↦ h C hC m, fun h C hC m ↦ h m C hC⟩

/-- Let `M` be finitely generated over `Λ` and `R` noetherian and profinite. A representation `ρ` on
`M` is FG-continuous exactly when, over every compact subset `C` of the group, the action is a map
of condensed modules: some endomorphism of the FG-continuous functions `C → M`, linear over the
FG-continuous functions `C → Λ`, is given at each constant function `m` by `g ↦ ρ g m`. -/
theorem isFGContinuous_iff_exists_linearMap [Module.Finite Λ M] :
    IsFGContinuous R ρ ↔ ∀ C : Set W, IsCompact C →
      ∃ F : Module.End (fgContinuousSubalgebra R C Λ) (fgContinuousSubmodule R C M),
        ∀ m (g : C), (F (constFGContinuousLinearMap R C M m) : C → M) g = ρ g m := by
  refine ⟨fun hρ C hC ↦ ⟨fgContinuousHomToLinearMap R C Λ M M
    ⟨_, mem_fgContinuousSubmodule.2 (hρ.fgContinuous_restrict C hC)⟩, by simp⟩,
    fun h ↦ isFGContinuous_iff_forall_apply.2 fun m C hC ↦ ?_⟩
  obtain ⟨F, hF⟩ := h C hC
  exact funext (hF m) ▸
    mem_fgContinuousSubmodule.1 (F (constFGContinuousLinearMap R C M m)).property

variable {N : Type*} [AddCommGroup N] [Module R N] [Module Λ N] [IsScalarTower R Λ N]
  {σ : Representation Λ W N}

/-- For an intertwining map `f`, the pairs `(ρ g, σ g)` lie in the `R`-module of the pairs `(a, b)`
of endomorphisms with `f ∘ a = b ∘ f`. If a linear map `ψ` is injective on this module and
`ψ (ρ g, σ g)` is FG-continuous in `g`, then so is `(ρ g, σ g)`. -/
private theorem fgContinuous_prodMk_of_intertwiningMap (f : ρ.IntertwiningMap σ) {P : Type*}
    [AddCommGroup P] [Module R P] (ψ : Module.End Λ M × Module.End Λ N →ₗ[R] P)
    (hψ : ∀ a b, f.toLinearMap ∘ₗ a = b ∘ₗ f.toLinearMap → ψ (a, b) = 0 → a = 0 ∧ b = 0) {C : Set W}
    (h : FGContinuous R fun g : C ↦ ψ (ρ g, σ g)) : FGContinuous R fun g : C ↦ (ρ g, σ g) := by
  let E : Submodule R (Module.End Λ M × Module.End Λ N) := LinearMap.eqLocus
    (LinearMap.compRight R f.toLinearMap ∘ₗ .fst R _ _)
    (LinearMap.lcomp R N f.toLinearMap ∘ₗ .snd R _ _)
  have hE (g : W) : (ρ g, σ g) ∈ E := f.isIntertwining' g
  have hinj : Function.Injective (ψ ∘ₗ E.subtype) := (injective_iff_map_eq_zero _).2
    fun x hx ↦ Subtype.ext (Prod.ext_iff.2 (hψ _ _ x.property hx))
  exact ((fgContinuous_comp_iff_of_injective (f := fun g : C ↦ ⟨_, hE g⟩) _ hinj).1 h).map E.subtype

/-- A representation with an injective intertwining map to an FG-continuous representation is
FG-continuous; in particular FG-continuity passes to subrepresentations. -/
theorem IsFGContinuous.of_injective (hσ : IsFGContinuous R σ) (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) : IsFGContinuous R ρ where
  fgContinuous_restrict C hC :=
    (fgContinuous_prodMk_of_intertwiningMap f (.snd R _ _) (fun a b hab hb ↦ by
      obtain rfl : b = 0 := hb
      exact ⟨LinearMap.ext fun m ↦ hf (by simpa using LinearMap.congr_fun hab m), rfl⟩)
      (hσ.fgContinuous_restrict C hC)).map (.fst R _ _)

/-- A representation that receives a surjective intertwining map from an FG-continuous
representation is FG-continuous; in particular FG-continuity passes to quotients. -/
theorem IsFGContinuous.of_surjective (hρ : IsFGContinuous R ρ) (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) : IsFGContinuous R σ where
  fgContinuous_restrict C hC :=
    (fgContinuous_prodMk_of_intertwiningMap f (.fst R _ _) (fun a b hab ha ↦ by
      obtain rfl : a = 0 := ha
      refine ⟨rfl, LinearMap.ext fun n ↦ ?_⟩
      obtain ⟨m, rfl⟩ := hf n
      simpa using (LinearMap.congr_fun hab m).symm)
      (hρ.fgContinuous_restrict C hC)).map (.snd R _ _)

/-- A subrepresentation of an FG-continuous representation is FG-continuous. -/
instance [hρ : IsFGContinuous R ρ] (ρ' : Subrepresentation ρ) :
    IsFGContinuous R ρ'.toRepresentation :=
  hρ.of_injective ρ'.subtype ρ'.subtype_injective

/-- The quotient of an FG-continuous representation by an invariant submodule is FG-continuous. -/
instance [hρ : IsFGContinuous R ρ] (V : Submodule Λ M) (le_comap : ∀ g, V ≤ V.comap (ρ g)) :
    IsFGContinuous R (ρ.quotient V le_comap) :=
  hρ.of_surjective ⟨V.mkQ, fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩ V.mkQ_surjective

end Finite

/-! ### Tensor products and extension of scalars -/

section Tensor

variable {R Λ W M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CommRing Λ]
  [Algebra R Λ] [Monoid W] [TopologicalSpace W] [AddCommGroup M] [Module R M] [Module Λ M]
  [IsScalarTower R Λ M] {ρ : Representation Λ W M}

/-- The tensor product of two FG-continuous representations is FG-continuous. -/
instance IsFGContinuous.tprod {N : Type*} [AddCommGroup N] [Module R N] [Module Λ N]
    [IsScalarTower R Λ N] {σ : Representation Λ W N} [hρ : IsFGContinuous R ρ]
    [hσ : IsFGContinuous R σ] : IsFGContinuous R (ρ.tprod σ) where
  fgContinuous_restrict C hC := by
    simpa using (hρ.fgContinuous_restrict C hC).map₂ (hσ.fgContinuous_restrict C hC)
      ((TensorProduct.mapBilinear (.id Λ) M N M N).restrictScalars₁₂ R R)

end Tensor

/-- Extension of scalars preserves FG-continuity. For `Λ = R = ℤ_ℓ`, this gives an FG-continuous
representation over every `ℤ_ℓ`-algebra `A` from a continuous one on a finitely generated
`ℤ_ℓ`-module. -/
instance IsFGContinuous.baseChange {R Λ W M : Type*} [CommSemiring R] [TopologicalSpace R]
    [CommSemiring Λ] [Algebra R Λ] [Monoid W] [TopologicalSpace W] [AddCommMonoid M] [Module R M]
    [Module Λ M] [IsScalarTower R Λ M] {ρ : Representation Λ W M} (A : Type*) [Semiring A]
    [Algebra Λ A] [Algebra R A] [IsScalarTower R Λ A] [hρ : IsFGContinuous R ρ] :
    IsFGContinuous R (ρ.baseChange A) where
  fgContinuous_restrict C hC := by
    simpa using (hρ.fgContinuous_restrict C hC).map
      ((LinearMap.baseChangeHom Λ A M M).restrictScalars R)

/-! ### Comparison with continuity -/

section Continuous

variable {R Λ W M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R] [IsNoetherianRing R] [Ring Λ] [Algebra R Λ]
  [Monoid W] [TopologicalSpace W] [CompactlyCoherentSpace W] [AddCommGroup M] [Module R M]
  [Module Λ M] [IsScalarTower R Λ M] [TopologicalSpace M]
  {ρ : Representation Λ W M}

/-- If, on compact spaces, the FG-continuous functions to `M` are the continuous ones, then the
FG-continuous representations on `M` are those with continuous orbit maps. -/
private theorem isFGContinuous_iff_forall_continuous_of_forall [Module.Finite Λ M]
    (h : ∀ (C : Set W) (f : C → M), IsCompact C → (FGContinuous R f ↔ Continuous f)) :
    IsFGContinuous R ρ ↔ ∀ m, Continuous fun g ↦ ρ g m := by
  simp_rw [isFGContinuous_iff_forall_apply,
    CompactlyCoherentSpace.isCoherentWith.continuous_iff, continuousOn_iff_continuous_domRestrict]
  exact forall_congr' fun m ↦ forall₂_congr fun C hC ↦ h C _ hC

/-- Let `M` be finitely generated over the noetherian profinite ring `R`, with its module topology;
for `R = ℤ_ℓ` this is the `ℓ`-adic topology. The FG-continuous representations on `M` are those with
continuous orbit maps. -/
theorem isFGContinuous_iff_forall_continuous [Module.Finite R M] [IsModuleTopology R M] :
    IsFGContinuous R ρ ↔ ∀ m, Continuous fun g ↦ ρ g m :=
  have : Module.Finite Λ M := .of_restrictScalars_finite R Λ M
  isFGContinuous_iff_forall_continuous_of_forall fun _ _ _ ↦ fgContinuous_iff_continuous

/-- Let `M` be a Hausdorff topological `R`-module with a finitely generated open submodule, such as
a finite-dimensional vector space over `ℚ_ℓ` for `R = ℤ_ℓ`. The FG-continuous representations on `M`
are those with continuous orbit maps. -/
theorem isFGContinuous_iff_forall_continuous_of_isOpen [Module.Finite Λ M] [T2Space M]
    [ContinuousAdd M] [ContinuousSMul R M] {N : Submodule R M} (hN : N.FG)
    (hNo : IsOpen (N : Set M)) :
    IsFGContinuous R ρ ↔ ∀ m, Continuous fun g ↦ ρ g m :=
  isFGContinuous_iff_forall_continuous_of_forall fun _ _ hC ↦
    have := isCompact_iff_compactSpace.1 hC
    fgContinuous_iff_continuous_of_isOpen hN hNo

end Continuous

/-! ### Comparison with smoothness -/

section Smooth

variable {R Λ W M : Type*} [TopologicalSpace R] [Ring Λ] [Group W] [TopologicalSpace W]
  [AddCommGroup M] [Module Λ M] {ρ : Representation Λ W M}

/-- A smooth representation on a finitely generated module is FG-continuous over every topological
ring: an open subgroup acts trivially, so `g ↦ ρ g` is locally constant. -/
theorem IsSmooth.isFGContinuous [Semiring R] [Module R M] [SMulCommClass Λ R M]
    [SeparatelyContinuousMul W] [Module.Finite Λ M] [hρ : IsSmooth ρ] : IsFGContinuous R ρ := by
  obtain ⟨U, hU, hUρ⟩ := hρ.exists_isOpen_forall_le_stabilizer
  have h : IsLocallyConstant ρ := ρ.isLocallyConstant_of_isOpen_ker <|
    Subgroup.isOpen_mono (fun g hg ↦ LinearMap.ext fun m ↦ mem_stabilizer.1 (hUρ m hg)) hU
  exact ⟨fun C hC ↦
    have := isCompact_iff_compactSpace.1 hC
    .of_isLocallyConstant (h.comp_continuous continuous_subtypeVal)⟩

/-- Suppose that the elements of `M` have open annihilators in `R`; for `R = ℤ_ℓ` this says that
each of them is killed by a power of `ℓ`. Then the FG-continuous representations on a finitely
generated module `M` are the smooth ones. -/
theorem isFGContinuous_iff_isSmooth_of_isOpen_torsionOf [Ring R] [ContinuousAdd R]
    [Module R M] [SMulCommClass Λ R M] [SeparatelyContinuousMul W] [CompactlyCoherentSpace W]
    [Module.Finite Λ M]
    (h : ∀ m : M, IsOpen (Ideal.torsionOf R M m : Set R)) :
    IsFGContinuous R ρ ↔ IsSmooth ρ := by
  refine ⟨fun hρ ↦ ⟨fun m ↦ ?_⟩, fun _ ↦ IsSmooth.isFGContinuous⟩
  refine CompactlyCoherentSpace.isOpen_iff.2 fun C hC ↦ ?_
  have := isCompact_iff_compactSpace.1 hC
  have hm := (fgContinuous_iff_isLocallyConstant_of_isOpen_torsionOf h).1
    ((hρ.fgContinuous_restrict C hC).map (LinearMap.applyₗ' R m))
  simpa [Set.preimage, mem_stabilizer] using hm.isOpen_fiber m

end Smooth

end Representation
