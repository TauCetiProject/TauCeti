/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Twisting a sheaf supported on a semilocal scheme by a vector bundle

Let `f : Z ⟶ X` be a morphism from an affine scheme `Z` whose ring of global functions has
finitely many maximal ideals, for instance a scheme finite over a field, and let `E` be a finite
locally free sheaf of constant rank `r` on `X`. For every sheaf of modules `G` on `Z`,

`E ⊗ f_* G ≅ f_* (f^* E ⊗ G) ≅ f_* (G^r) ≅ (f_* G)^r`,

by the projection formula and because the vector bundle `f^* E` on the semilocal scheme `Z` is
trivial. Consequently the truncated Euler characteristic over a field `k` is multiplied by the
rank: `χ(X, E ⊗ f_* G) = r · χ(X, f_* G)`.

Applied to the inclusion of a closed subscheme finite over `k`, this computes the Euler
characteristic of a sheaf with finite support twisted by a vector bundle. Indeed, if `X` is
locally of finite type over `k`, a quasi-coherent sheaf `M` of finite type with finite support is
the pushforward of a module on its scheme-theoretic support `V(Ann M)`, which is finite over `k`
(`AlgebraicGeometry.Scheme.Modules.isFinite_subschemeι_annihilator_comp`), so
`χ(X, E ⊗ M) = r · χ(X, M)`. On a curve this is the input showing that a modification of a vector
bundle `E` with finitely supported cokernel changes the degree of `V ⊗ E` by `rank V` times the
change in the degree of `E`.

More generally, on a scheme proper over `k`, of any dimension, the invariant
`χ(X, E ⊗ M) - r · χ(X, M)` of a coherent sheaf `M` is unchanged along a morphism `M ⟶ N` of
coherent sheaves bijective on stalks at all but finitely many points: its kernel and its cokernel
have finite support, so they and their twists by `E` have no cohomology in positive degrees, and
the Euler characteristic is additive along the two short exact sequences through the image.

## Main results

* `AlgebraicGeometry.Scheme.Hom.eulerCharBelow_tensor_pushforward`:
  `χ(X, E ⊗ f_* G) = r · χ(X, f_* G)` for every truncation degree, with no finiteness hypothesis.
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensor_of_finite_support`:
  `χ(X, E ⊗ M) = r · χ(X, M)` for a coherent sheaf `M` with finite support on a scheme locally of
  finite type over `k`.
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensor_sub_mul_eq_of_finite`:
  `χ(X, E ⊗ M) - r · χ(X, M) = χ(X, E ⊗ N) - r · χ(X, N)` for a morphism `M ⟶ N` of coherent
  sheaves on a scheme proper over `k`, bijective on stalks away from finitely many points, for the
  Euler characteristics truncated at any degree `≥ 2`.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ),
  where `χ(X, E ⊗ F) = r · χ(X, F)` is shown for a coherent sheaf `F` with finite support.
-/

public section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}} (f : Z ⟶ X) [IsAffine Z] [Finite (MaximalSpectrum Γ(Z, ⊤))]

/-- **Twisting by a vector bundle multiplies the Euler characteristic by the rank.** Let `Z` be
an affine scheme with finitely many closed points, `f : Z ⟶ X` a morphism and `E` a vector bundle
of constant rank `r` on `X`. For every sheaf of modules `G` on `Z`, the truncated Euler
characteristic over `k` satisfies `χ(X, E ⊗ f_* G) = r · χ(X, f_* G)`: the pullback of `E` to the
semilocal scheme `Z` is trivial, so `E ⊗ f_* G ≅ (f_* G)^r` by the projection formula. -/
theorem eulerCharBelow_tensor_pushforward (k : Type u) [Field k] [X.Over (Spec (.of k))] {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X r) (G : Z.Modules) (n : ℕ) :
    eulerCharBelow k X (E.obj.obj ⊗ (pushforward f).obj G) n =
      r * eulerCharBelow k X ((pushforward f).obj G) n := by
  rw [eulerCharBelow_congr k (f.tensorPushforwardIsoBiproduct E G),
    eulerCharBelow_biproduct_const, Fintype.card_fin]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Twisting a finitely supported sheaf by a vector bundle multiplies the Euler characteristic
by the rank.** Let `X` be a scheme locally of finite type over a field `k`, `E` a vector bundle of
constant rank `r` on `X` and `M` a quasi-coherent sheaf of finite type whose support
`{x | M_x ≠ 0}` is finite. Then `χ(X, E ⊗ M) = r · χ(X, M)` for every truncation degree. -/
theorem eulerCharBelow_tensor_of_finite_support (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) (n : ℕ) :
    eulerCharBelow k X (E.obj.obj ⊗ M) n = r * eulerCharBelow k X M n := by
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  -- Use the finite scheme-theoretic support and its pushforward presentation of `M`.
  obtain ⟨Z, ι, _, _, G, _, _, -, ⟨e⟩⟩ :=
    exists_iso_pushforward_of_finite_support M (X ↘ Spec (.of k)) hM
  have : IsLocallyArtinian Z := .of_locallyQuasiFinite (ι ≫ X ↘ Spec (.of k))
  have : IsAffine Z := isAffine_of_isAffineHom (ι ≫ X ↘ Spec (.of k))
  rw [eulerCharBelow_congr k (whiskerLeftIso E.obj.obj e), eulerCharBelow_congr k e,
    Scheme.Hom.eulerCharBelow_tensor_pushforward]

/-- Twisting a finitely supported sheaf by a vector bundle keeps its cohomology zero in positive
degrees: `E ⊗ M ≅ M^{⊕r}` as `M` is pushed forward from its scheme-theoretic support, a scheme
finite over `k`, on which `E` is trivial. -/
private theorem subsingleton_cohomology_succ_tensor_of_finite_support (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X r) (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) (i : ℕ) :
    Subsingleton (Cohomology (E.obj.obj ⊗ M) (i + 1)) := by
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  obtain ⟨Z, ι, _, _, G, _, _, -, ⟨e⟩⟩ :=
    exists_iso_pushforward_of_finite_support M (X ↘ Spec (.of k)) hM
  have : IsLocallyArtinian Z := .of_locallyQuasiFinite (ι ≫ X ↘ Spec (.of k))
  have : IsAffine Z := isAffine_of_isAffineHom (ι ≫ X ↘ Spec (.of k))
  have := subsingleton_cohomology_succ_of_finite_support k M hM i
  have hsum : Subsingleton (Cohomology (⨁ fun _ : Fin r ↦ M) (i + 1)) :=
    (cohomologyBiproductLinearEquiv k _ (i + 1)).injective.subsingleton
  exact (subsingleton_cohomology_congr (whiskerLeftIso E.obj.obj e ≪≫
    ι.tensorPushforwardIsoBiproduct E G ≪≫ biproduct.mapIso fun _ ↦ e.symm) (i + 1)).mpr hsum

/-- **Twisting by a vector bundle is additive up to the rank in short exact sequences.** On a
scheme `X` proper over a field `k`, let `E` be a vector bundle of constant rank `r` and
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` a short exact sequence of coherent sheaves. If the connecting maps
`Hⁿ(X, M₃) → Hⁿ⁺¹(X, M₁)` and `Hⁿ(X, E ⊗ M₃) → Hⁿ⁺¹(X, E ⊗ M₁)` vanish, then
`χ(X, E ⊗ M) - r · χ(X, M)`, truncated at `n + 1`, is additive along it. -/
private theorem eulerCharBelow_tensor_sub_mul_add_of_shortExact (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X r) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] (n : ℕ)
    (hδ : cohomologyδBaseLinear k X hS n (n + 1) rfl = 0)
    (hδE : cohomologyδBaseLinear k X (shortExact_map_tensorLeft E.obj.obj hS) n (n + 1) rfl = 0) :
    eulerCharBelow k X (E.obj.obj ⊗ S.X₂) (n + 1) - r * eulerCharBelow k X S.X₂ (n + 1) =
      (eulerCharBelow k X (E.obj.obj ⊗ S.X₁) (n + 1) - r * eulerCharBelow k X S.X₁ (n + 1)) +
        (eulerCharBelow k X (E.obj.obj ⊗ S.X₃) (n + 1) - r * eulerCharBelow k X S.X₃ (n + 1)) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  -- The Euler characteristic is additive along a short exact sequence of coherent sheaves whose
  -- connecting map out of the top degree of the truncation vanishes, by finiteness of cohomology.
  have hχ (T : ShortComplex X.Modules) (hT : T.ShortExact) [T.X₁.IsFinitePresentation]
      [T.X₂.IsFinitePresentation] (hTδ : cohomologyδBaseLinear k X hT n (n + 1) rfl = 0) :
      eulerCharBelow k X T.X₂ (n + 1) =
        eulerCharBelow k X T.X₁ (n + 1) + eulerCharBelow k X T.X₃ (n + 1) :=
    eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k hT n
      (fun i _ _ ↦ finite_cohomology_of_isProper k T.X₁ i)
      (fun i _ ↦ finite_cohomology_of_isProper k T.X₂ i) hTδ
  -- Tensoring with the vector bundle `E` keeps the sequence short exact and coherent.
  have h₂ : eulerCharBelow k X (E.obj.obj ⊗ S.X₂) (n + 1) =
      eulerCharBelow k X (E.obj.obj ⊗ S.X₁) (n + 1) +
        eulerCharBelow k X (E.obj.obj ⊗ S.X₃) (n + 1) :=
    @hχ _ (shortExact_map_tensorLeft E.obj.obj hS)
      (isFinitePresentation_tensorObj X E.obj.obj S.X₁)
      (isFinitePresentation_tensorObj X E.obj.obj S.X₂) hδE
  rw [hχ S hS hδ, h₂]
  ring

/-- **Twisting by a vector bundle away from finitely many points.** On a scheme `X` proper over a
field `k`, of any dimension, reducible and nonreduced ones included, let `E` be a vector bundle of
constant rank `r` and `φ : M ⟶ N` a morphism of coherent sheaves which is bijective on the stalks
at all but finitely many points. Then
`χ(X, E ⊗ M) - r · χ(X, M) = χ(X, E ⊗ N) - r · χ(X, N)` for the Euler characteristics truncated at
any degree `n + 2 ≥ 2`, which are the full Euler characteristics once `n + 2` exceeds the dimension
of `X`. The kernel and the cokernel of `φ` are supported on finitely many points, so they and their
twists by `E` have no cohomology in positive degrees
(`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_finite_support`), and twisting
them by `E` multiplies the Euler characteristic by `r`
(`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensor_of_finite_support`). -/
theorem eulerCharBelow_tensor_sub_mul_eq_of_finite (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank X r) {M N : X.Modules}
    [M.IsFinitePresentation] [N.IsFinitePresentation] (φ : M ⟶ N)
    (hφ : {x : X | ¬ Function.Bijective (φ.stalkₗ x)}.Finite) (n : ℕ) :
    eulerCharBelow k X (E.obj.obj ⊗ M) (n + 2) - r * eulerCharBelow k X M (n + 2) =
      eulerCharBelow k X (E.obj.obj ⊗ N) (n + 2) - r * eulerCharBelow k X N (n + 2) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : (image φ).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image φ)).isFinitePresentation
  -- The kernel and the cokernel of `φ` vanish wherever `φ` is bijective on stalks.
  have hK : {x : X | Nontrivial ((kernel φ).presheaf.stalk x)}.Finite :=
    hφ.subset fun x hx h ↦ (not_nontrivial_iff_subsingleton.mpr
      (φ.subsingleton_stalk_kernel_of_injective_stalkₗ h.1)) hx
  have hC : {x : X | Nontrivial ((cokernel φ).presheaf.stalk x)}.Finite :=
    hφ.subset fun x hx h ↦ (not_nontrivial_iff_subsingleton.mpr
      (φ.subsingleton_stalk_cokernel_of_surjective_stalkₗ h.2)) hx
  have hK' := eulerCharBelow_tensor_of_finite_support k E (kernel φ) hK (n + 2)
  have hC' := eulerCharBelow_tensor_of_finite_support k E (cokernel φ) hC (n + 2)
  -- `0 → ker φ → M → im φ → 0` and `0 → im φ → N → coker φ → 0` are short exact, and their
  -- connecting maps out of `Hⁿ⁺¹` vanish: into the kernel's `Hⁿ⁺²`, and out of the cokernel's
  -- `Hⁿ⁺¹`, both zero, also after twisting by `E`.
  have hK₀ := subsingleton_cohomology_succ_of_finite_support k (kernel φ) hK (n + 1)
  have hKE := subsingleton_cohomology_succ_tensor_of_finite_support k E (kernel φ) hK (n + 1)
  have hC₀ := subsingleton_cohomology_succ_of_finite_support k (cokernel φ) hC n
  have hCE := subsingleton_cohomology_succ_tensor_of_finite_support k E (cokernel φ) hC n
  have h₁ := eulerCharBelow_tensor_sub_mul_add_of_shortExact k E
    (ShortComplex.exact_kernel φ).shortExact_factorThruImage (n + 1)
    (LinearMap.ext fun _ ↦ @Subsingleton.elim _ hK₀ _ _)
    (LinearMap.ext fun _ ↦ @Subsingleton.elim _ hKE _ _)
  have h₂ := eulerCharBelow_tensor_sub_mul_add_of_shortExact k E
    (ShortComplex.shortExact_image_ι_cokernel_π φ) (n + 1)
    (LinearMap.ext fun x ↦ by rw [@Subsingleton.elim _ hC₀ x 0, map_zero, LinearMap.zero_apply])
    (LinearMap.ext fun x ↦ by rw [@Subsingleton.elim _ hCE x 0, map_zero, LinearMap.zero_apply])
  dsimp only at h₁ h₂
  rw [h₁, h₂, hK', hC']
  ring

end AlgebraicGeometry.Scheme.Modules
