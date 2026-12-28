/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.JacobsonSpace
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteScheme
public import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-!
# The Euler characteristic of a sheaf with finite support

Let `X` be a scheme locally of finite type over a field `k` and `M` a quasi-coherent sheaf of
finite type on `X` whose support `{x | M_x ≠ 0}` is finite. Then `M` has no cohomology in positive
degrees, and its Euler characteristic is a sum of local contributions:

`χ(X, M) = dim_k Γ(X, M) = Σ_x [κ(x) : k] · ℓ_{𝒪_{X,x}}(M_x)`

(`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finsum_of_finite_support` and
`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_finite_support`). Only the
finitely many points of the support contribute. No properness or dimension hypothesis is needed.

The first equality holds for every `𝒪_X`-module with finite support, and only uses that the space
`X` is Jacobson: sections extend by zero, so such a module is flasque
(`AlgebraicGeometry.Scheme.Modules.isFlasque_of_finite_support`) and has no cohomology in positive
degrees (`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_finite_support`).

For the second equality, the sheaf `M` is the direct image of `G = ι^* M` along the inclusion
`ι : Z ⟶ X` of its scheme-theoretic support `Z = V(Ann M)`, which is finite over `k`
(`AlgebraicGeometry.Scheme.Modules.isFinite_subschemeι_annihilator_comp`). Direct image along a
closed immersion preserves cohomology. On `Z`, the ring `A = Γ(Z, 𝒪_Z)` is a finite `k`-algebra,
hence the product of its localizations, so the finite `A`-module `Γ(Z, G)` is the product of its
localizations `A_𝔮 ⊗_A Γ(Z, G) ≅ G_z` at the points `z` of `Z`; the `k`-dimension of the module
`G_z` over the local `k`-algebra `𝒪_{Z,z}` is `ℓ(G_z) · [κ(z) : k]`
(`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_isFinite`, in
`TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteScheme`). Finally, `ι` identifies the stalk
`G_z` with `M_{ι z}`, and lengths over `𝒪_{Z,z}` with lengths over `𝒪_{X,ι z}`
(`AlgebraicGeometry.Scheme.Modules.length_stalk_pushforward`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finrank_globalSections_of_finite_support`:
  the Euler characteristic of a module with finite support on a Jacobson scheme is `dim_k Γ(X, M)`.
* `AlgebraicGeometry.Scheme.Modules.moduleFinite_cohomology_of_finite_support`: over an Artinian
  commutative ring, a coherent sheaf with finite support has finitely generated cohomology in every
  degree. In particular its global sections form a finitely generated module
  (`AlgebraicGeometry.Scheme.Modules.moduleFinite_globalSections_of_finite_support`).
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finsum_of_finite_support`: the Euler
  characteristic of a coherent sheaf with finite support, truncated in any positive degree, is
  `Σ_x [κ(x) : k] · ℓ(M_x)`.
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_of_length_stalk_eq`: two such sheaves whose
  stalks have the same lengths have the same Euler characteristic.
* `AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_finite_support`: the same
  formula for `dim_k Γ(X, M)`.

## References

* [The Stacks Project, Lemma 33.33.3](https://stacks.math.columbia.edu/tag/0AYT): for a coherent
  sheaf `F` with zero-dimensional support, `H⁰(X, F) = ⊕_x F_x`, `Hⁱ(X, F) = 0` for `i > 0` and
  `χ(X, F) = dim_k H⁰(X, F)`.
-/

public section

open CategoryTheory TopologicalSpace Module TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

section Artinian

variable (R : Type u) [CommRing R] [IsArtinianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [LocallyOfFiniteType (X ↘ Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
  (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite)
include hM

/-- **Finiteness of the cohomology of a sheaf with finite support.** On a scheme locally of finite
type over an Artinian commutative ring `R`, for instance a field, a quasi-coherent sheaf of finite
type with finite support has finitely generated cohomology over `R` in every degree. -/
theorem moduleFinite_cohomology_of_finite_support (n : ℕ) : Module.Finite R (Cohomology M n) := by
  have : IsLocallyArtinian (Spec (.of R)) := Scheme.isLocallyArtinianScheme_Spec.mpr ‹_›
  obtain ⟨Z, ι, _, hfin, G, _, _, -, ⟨e⟩⟩ :=
    exists_iso_pushforward_of_finite_support M (X ↘ Spec (.of R)) hM
  -- The structure morphism of `Z` is the finite composite supplied by the support lemma.
  let : Z.Over (Spec (.of R)) := ⟨ι ≫ X ↘ Spec (.of R)⟩
  have : IsFinite (Z ↘ Spec (.of R)) := hfin
  have : ι.IsOver (Spec (.of R)) := ⟨rfl⟩
  have := moduleFinite_cohomology_of_isFinite_over_spec R G n
  exact .equiv <| (ι.cohomologyPushforwardBaseLinearEquiv R G n).symm.trans
    (cohomologyBaseLinearEquivOfIso R e n).symm

/-- On a scheme locally of finite type over an Artinian commutative ring `R`, for instance a field,
the global sections of a quasi-coherent sheaf of finite type with finite support form a finitely
generated `R`-module. -/
theorem moduleFinite_globalSections_of_finite_support : Module.Finite R Γ(M, ⊤) :=
  have := moduleFinite_cohomology_of_finite_support R M hM 0
  .equiv (cohomologyZeroBaseLinearEquiv R X M)

end Artinian

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section Jacobson

variable [JacobsonSpace X] (M : X.Modules) (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite)
include hM

/-- **The Euler characteristic of a sheaf with finite support is the dimension of its global
sections**, on a scheme over a field `k` whose underlying space is Jacobson, in every positive
truncation degree. -/
theorem eulerCharBelow_eq_finrank_globalSections_of_finite_support (n : ℕ) :
    eulerCharBelow k X M (n + 1) = finrank k Γ(M, ⊤) := by
  rw [eulerCharBelow_eq_of_subsingleton_cohomology k M (Nat.le_add_left 1 n) fun
      | i + 1, _, _ => M.subsingleton_cohomology_succ_of_finite_support hM i]
  simp

end Jacobson

variable [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- **The Euler characteristic of a sheaf with finite support is a sum of local lengths.** Let `X`
be a scheme locally of finite type over a field `k` and `M` a quasi-coherent sheaf of finite type
whose support `{x | M_x ≠ 0}` is finite. Then
`χ(X, M) = Σ_x [κ(x) : k] · ℓ_{𝒪_{X,x}}(M_x)`, the sum running over the finitely many points of
the support. Since `M` has no cohomology in positive degrees
(`Scheme.Modules.subsingleton_cohomology_succ_of_finite_support`), the truncation degree `n + 1`
may be any positive integer. -/
theorem eulerCharBelow_eq_finsum_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) (n : ℕ) :
    eulerCharBelow k X M (n + 1) = ((∑ᶠ x : X, (X ↘ Spec (.of k)).residueDegree x *
      (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat : ℕ) : ℤ) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  obtain ⟨Z, ι, _, hfin, G, _, _, hι, ⟨e⟩⟩ :=
    exists_iso_pushforward_of_finite_support M (X ↘ Spec (.of k)) hM
  -- The structure morphism of `Z` is the finite composite supplied by the support lemma.
  let : Z.Over (Spec (.of k)) := ⟨ι ≫ X ↘ Spec (.of k)⟩
  have : IsFinite (Z ↘ Spec (.of k)) := hfin
  have : ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  rw [eulerCharBelow_eq_finrank_globalSections_of_finite_support k M hM,
    ← finrank_cohomology_zero_eq_finrank_globalSections, finrank_cohomology_congr k e 0,
    ι.finrank_cohomology_pushforward k G 0, finrank_cohomology_zero_eq_finrank_globalSections,
    finrank_globalSections_eq_finsum_of_isFinite k G]
  congr 1
  -- Reindex the sum over `Z` by the points of `X`; the points off `Z` have `M_x = 0`.
  refine (finsum_congr fun z ↦ ?_).trans
    (TauCeti.finsum_comp_eq_of_injective ι.isClosedEmbedding.injective
      (fun x ↦ (X ↘ Spec (.of k)).residueDegree x *
        (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat) (fun x hx ↦ ?_))
  · rw [← comp_over ι (Spec (.of k)), Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks ι, mul_one,
      ← length_stalk_pushforward ι G z]
    let ε : M.presheaf.stalk (ι z) ≃ₗ[X.presheaf.stalk (ι z)]
        ((pushforward ι).obj G).presheaf.stalk (ι z) :=
      PresheafOfModules.stalkLinearEquivCommRing (ι z) ((toPresheafOfModules X).mapIso e)
    rw [ε.length_eq]
  · have : Subsingleton (M.presheaf.stalk x) := by
      rw [hι] at hx
      exact not_nontrivial_iff_subsingleton.mp hx
    simp [Module.length_eq_zero]

/-- **Sheaves with finite support and stalks of equal length have equal Euler characteristic.**
On a scheme locally of finite type over a field `k`, let `M` and `N` be quasi-coherent sheaves of
finite type such that `N` has finite support and `ℓ(M_x) = ℓ(N_x)` at every point `x`. Then `M`
has finite support too, and `χ(X, M) = χ(X, N)` in every positive truncation degree. -/
theorem eulerCharBelow_eq_of_length_stalk_eq (M N : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] [N.IsQuasicoherent] [N.IsFiniteType]
    (hlen : ∀ x, Module.length (X.presheaf.stalk x) (M.presheaf.stalk x) =
      Module.length (X.presheaf.stalk x) (N.presheaf.stalk x))
    (hN : {x : X | Nontrivial (N.presheaf.stalk x)}.Finite) (n : ℕ) :
    eulerCharBelow k X M (n + 1) = eulerCharBelow k X N (n + 1) := by
  -- `M` vanishes wherever `N` does, as the stalks have equal length.
  have hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite := by
    refine hN.subset fun x hx ↦ ?_
    by_contra h
    have hzero := (hlen x).trans (Module.length_eq_zero_iff.mpr
      (not_nontrivial_iff_subsingleton.mp h))
    exact not_nontrivial_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp hzero) hx
  rw [eulerCharBelow_eq_finsum_of_finite_support k M hM n,
    eulerCharBelow_eq_finsum_of_finite_support k N hN n]
  exact congrArg _ (finsum_congr fun x ↦ by rw [hlen x])

/-- **The global sections of a sheaf with finite support.** Let `X` be a scheme locally of finite
type over a field `k` and `M` a quasi-coherent sheaf of finite type with finite support. Then
`dim_k Γ(X, M) = Σ_x [κ(x) : k] · ℓ_{𝒪_{X,x}}(M_x)`. -/
theorem finrank_globalSections_eq_finsum_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) :
    finrank k Γ(M, ⊤) = ∑ᶠ x : X, (X ↘ Spec (.of k)).residueDegree x *
      (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have h := eulerCharBelow_eq_finsum_of_finite_support k M hM 0
  rw [eulerCharBelow_eq_finrank_globalSections_of_finite_support k M hM] at h
  exact_mod_cast h

end AlgebraicGeometry.Scheme.Modules
