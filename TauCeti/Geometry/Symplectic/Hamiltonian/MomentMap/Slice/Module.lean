/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation

/-!
# The symplectic slice as a smooth symplectic representation of the stabilizer

Let a Lie group `G` act smoothly on a finite-dimensional manifold `M` with a nondegenerate two-form
`σ`, and let the stabilizer `G_x` of `x ∈ M` preserve `σ`. The stabilizer acts on the symplectic
slice `V = W^σ ⧸ (W ∩ W^σ)` at `x` by `[u] ↦ [dg_x u]`
(`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceRepresentation`), preserving its reduced
symplectic form. This is the symplectic representation `V` of the Marle–Guillemin–Sternberg local
model `G ×_{G_x} (𝔪* × V)` of the action near the orbit of `x`.

The local model is a smooth manifold built from a smooth linear action of `G_x` on a normed space.
This file packages the symplectic slice in that form, on the type synonym
`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule I G hσ x` of the slice, identified
with it by `TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.linearEquiv`:

* it is a finite-dimensional normed space, with the norm of the coordinates in a basis: every norm
  on a finite-dimensional space induces the same topology and smooth structure;
* the stabilizer acts on it by the slice representation
  (`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.linearEquiv_smul`), whenever it
  preserves `σ`, a hypothesis supplied as a `Fact`, for instance by
  `TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.fact_mpullback_smul_stabilizer`
  when all of `G` preserves `σ`;
* it carries the reduced symplectic form `[u], [v] ↦ σ_x(u, v)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.symplecticForm`), which the action
  preserves
  (`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.symplecticForm_smul_smul`);
* for every smooth structure on the stabilizer for which it acts smoothly on `G`, as for an
  embedded Lie subgroup, the action is jointly smooth
  (`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.instContMDiffSMul`).

Smoothness comes from that of the tangent representation `g ↦ dg_x`
(`TauCeti.contMDiff_tangentRepresentation`): the action of `g` on the slice is `r ∘ dg_x ∘ t` for
fixed linear maps `t` lifting the slice to `T_x M` and `r` extending the quotient map from `W^σ` to
`T_x M`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule I G hσ x`: the symplectic slice
  at `x`, as a normed space with the action of the stabilizer of `x`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.linearEquiv`: its identification
  with the symplectic slice.
* `TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.symplecticForm`: its reduced
  symplectic form.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
-/

public section

noncomputable section

open MulAction
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {x : M}

namespace SmoothTwoForm.IsNondegenerate

variable (I G) in
/-- The **symplectic slice module** at `x`: the symplectic slice `W^σ ⧸ (W ∩ W^σ)` of the action
of `G` at `x` (`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice`), as a normed space on
which the stabilizer of `x` acts by `[u] ↦ [dg_x u]` whenever it preserves `σ`. It is a type
synonym of the symplectic slice, with the same linear structure
(`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule.linearEquiv`). -/
@[expose]
def SymplecticSliceModule (hσ : σ.IsNondegenerate) (x : M) : Type _ :=
  -- The body is exposed for the instances below, which are public and read the module as the
  -- slice; other files go through `linearEquiv`.
  hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x

namespace SymplecticSliceModule

variable (hσ : σ.IsNondegenerate)

instance instAddCommGroup : AddCommGroup (SymplecticSliceModule I G hσ x) :=
  inferInstanceAs (AddCommGroup (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x))

instance instModule : Module ℝ (SymplecticSliceModule I G hσ x) :=
  inferInstanceAs (Module ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x))

instance instFiniteDimensional : FiniteDimensional ℝ (SymplecticSliceModule I G hσ x) := by
  have : FiniteDimensional ℝ (TangentSpace I' x) := inferInstanceAs (FiniteDimensional ℝ E')
  exact inferInstanceAs
    (FiniteDimensional ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x))

/-- The symplectic slice module is the symplectic slice, with the same linear structure. -/
def linearEquiv : SymplecticSliceModule I G hσ x ≃ₗ[ℝ]
    hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x :=
  LinearEquiv.refl ℝ _

/-- The norm of the symplectic slice module, read in the coordinates of a basis. The slice is
finite-dimensional, so every norm induces its canonical topology and smooth structure. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SymplecticSliceModule I G hσ x) :=
  NormedAddCommGroup.induced _ _ (Module.finBasis ℝ (SymplecticSliceModule I G hσ x)).equivFun
    (Module.finBasis ℝ (SymplecticSliceModule I G hσ x)).equivFun.injective

instance instNormedSpace : NormedSpace ℝ (SymplecticSliceModule I G hσ x) :=
  NormedSpace.induced ℝ _ _ (Module.finBasis ℝ (SymplecticSliceModule I G hσ x)).equivFun

/-- The **symplectic form of the slice module**: the reduced form `[u], [v] ↦ σ_x(u, v)` of the
symplectic slice. -/
def symplecticForm : SymplecticForm (SymplecticSliceModule I G hσ x) :=
  (hσ.symplecticFormAt x).reduction ((hσ.symplecticFormAt x).orthogonal
    ((InfinitesimalAction.fundamental I G I' M).orbitTangent x))

/-- The symplectic form of the slice module is the reduced form of the symplectic slice. -/
theorem symplecticForm_apply (v w : SymplecticSliceModule I G hσ x) :
    symplecticForm hσ v w =
      (hσ.symplecticFormAt x).reduction ((hσ.symplecticFormAt x).orthogonal
        ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)) (linearEquiv hσ v)
        (linearEquiv hσ w) :=
  (rfl)

/-! ### The action of the stabilizer -/

omit [CompleteSpace E] [LieGroup I ∞ G] [FiniteDimensional ℝ E'] in
/-- A two-form preserved by `G` is preserved by the stabilizer of `x`, as the `Fact` taken by the
action of the stabilizer on the symplectic slice module. -/
theorem fact_mpullback_smul_stabilizer
    (hσG : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Fact (∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :=
  ⟨fun g _ ↦ hσG g⟩

variable [hσG : Fact (∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
  (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)]

/-- The stabilizer of `x` acts on the symplectic slice module by the slice representation
`[u] ↦ [dg_x u]`. -/
instance instDistribMulAction :
    DistribMulAction (stabilizer G x) (SymplecticSliceModule I G hσ x) where
  smul g v := hσ.symplecticSliceRepresentation hσG.out g v
  -- In `one_smul` and `mul_smul`, `change` unfolds the `smul` field above and reads `v` in the
  -- symplectic slice through `linearEquiv`, the identity of the type synonym.
  one_smul v := by
    change hσ.symplecticSliceRepresentation hσG.out 1 (linearEquiv hσ v) = linearEquiv hσ v
    rw [map_one, one_apply_eq_self]
  mul_smul g h v := by
    change hσ.symplecticSliceRepresentation hσG.out (g * h) (linearEquiv hσ v) =
      hσ.symplecticSliceRepresentation hσG.out g
        (hσ.symplecticSliceRepresentation hσG.out h (linearEquiv hσ v))
    rw [map_mul, mul_apply_eq_comp]
  smul_zero g := map_zero (hσ.symplecticSliceRepresentation hσG.out g)
  smul_add g v w := map_add (hσ.symplecticSliceRepresentation hσG.out g) v w

/-- The stabilizer acts on the slice module by the slice representation. -/
@[simp]
theorem linearEquiv_smul (g : stabilizer G x) (v : SymplecticSliceModule I G hσ x) :
    linearEquiv hσ (g • v) = hσ.symplecticSliceRepresentation hσG.out g (linearEquiv hσ v) :=
  (rfl)

/-- The stabilizer acts on the class of `u ∈ W^σ` by `[u] ↦ [dg_x u]`. -/
@[simp]
theorem smul_mk (g : stabilizer G x)
    (u : (hσ.symplecticFormAt x).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)) :
    g • (linearEquiv (I := I) (G := G) hσ).symm (Submodule.Quotient.mk u) =
      (linearEquiv hσ).symm (Submodule.Quotient.mk ⟨tangentRepresentation
          (fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x) g u,
          hσ.tangentRepresentation_mem_orthogonal_orbitTangent hσG.out _ g u.property⟩) := by
  apply (linearEquiv hσ).injective
  rw [linearEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    symplecticSliceRepresentation_mk]

instance instSMulCommClass :
    SMulCommClass (stabilizer G x) ℝ (SymplecticSliceModule I G hσ x) where
  smul_comm g c v := (linearEquiv hσ).injective <| by
    simp only [linearEquiv_smul, map_smul]

/-- **The stabilizer acts on the slice module by linear symplectomorphisms.** -/
@[simp]
theorem symplecticForm_smul_smul (g : stabilizer G x) (v w : SymplecticSliceModule I G hσ x) :
    symplecticForm hσ (g • v) (g • w) = symplecticForm hσ v w :=
  (isSymplectomorphism_symplecticSliceRepresentation (I := I) hσ hσG.out g).apply v w

/-! ### Smoothness of the action -/

variable {FK HK : Type*} [NormedAddCommGroup FK] [NormedSpace ℝ FK] [TopologicalSpace HK]
  {J : ModelWithCorners ℝ FK HK} [ChartedSpace HK (stabilizer G x)]

/-- **The action of the stabilizer on the slice module is smooth**, for every smooth structure on
the stabilizer acting smoothly on `G`, for instance by left multiplication through a smooth
inclusion. -/
instance instContMDiffSMul [ContMDiffSMul J I ∞ (stabilizer G x) G] :
    ContMDiffSMul J 𝓘(ℝ, SymplecticSliceModule I G hσ x) ∞ (stabilizer G x)
      (SymplecticSliceModule I G hσ x) where
  contMDiff_smul := by
    have : FiniteDimensional ℝ (TangentSpace I' x) := inferInstanceAs (FiniteDimensional ℝ E')
    set U := (hσ.symplecticFormAt x).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)
    set q := Submodule.mkQ (LinearMap.ker ((hσ.symplecticFormAt x).toBilinForm.restrict U))
    -- A linear lift `s` of the slice to `W^σ`, and an extension `r` of the quotient map to `T_x M`.
    -- The `show`s below read the quotient of `W^σ` by the kernel of `σ` on it as its synonym
    -- `SymplecticSliceModule`, and the tangent space `T_x M` as its model space `E'`.
    obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    obtain ⟨r, hr⟩ := LinearMap.exists_extend (K := ℝ) (V := TangentSpace I' x)
      (show U →ₗ[ℝ] SymplecticSliceModule I G hσ x from q)
    set t : SymplecticSliceModule I G hσ x →L[ℝ] E' :=
      LinearMap.toContinuousLinearMap (show SymplecticSliceModule I G hσ x →ₗ[ℝ] E' from
        U.subtype ∘ₗ s)
    set r' : E' →L[ℝ] SymplecticSliceModule I G hσ x := LinearMap.toContinuousLinearMap r
    have hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
      fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
    -- The action of `g` is `r ∘ dg_x ∘ t`.
    have hact (g : stabilizer G x) (v : SymplecticSliceModule I G hσ x) :
        g • v = (r' ∘L (show E' →L[ℝ] E' from tangentRepresentation hd g) ∘L t) v := by
      have hsv : (Submodule.Quotient.mk (s v) : SymplecticSliceModule I G hσ x) = v :=
        DFunLike.congr_fun hs v
      have hmem := hσ.tangentRepresentation_mem_orthogonal_orbitTangent hσG.out hd g (s v).property
      have h := DFunLike.congr_fun hr ⟨tangentRepresentation hd g (U.subtype (s v)), hmem⟩
      -- `change` unfolds the composite `r' ∘L dg_x ∘L t` applied to `v`.
      change g • v = r (tangentRepresentation hd g (U.subtype (s v)))
      conv_lhs => rw [← hsv]
      exact (smul_mk hσ g (s v)).trans h.symm
    have hrep := contMDiff_tangentRepresentation (J := J) hd
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := J) (stabilizer G x))
    have hop : ContMDiff J 𝓘(ℝ, SymplecticSliceModule I G hσ x →L[ℝ] SymplecticSliceModule I G hσ x)
        ∞ fun g : stabilizer G x ↦
          r' ∘L (show E' →L[ℝ] E' from tangentRepresentation hd g) ∘L t :=
      contMDiff_const.clm_comp (hrep.clm_comp contMDiff_const)
    exact (hop.comp contMDiff_fst).clm_apply contMDiff_snd |>.congr fun p ↦ hact p.1 p.2

end SymplecticSliceModule

end SmoothTwoForm.IsNondegenerate

end TauCeti
