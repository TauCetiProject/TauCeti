/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Multiples of a sheaf of modules as modules on a closed subscheme

Let `M` be a quasi-coherent sheaf of modules on a scheme `X` and `f` a global function. The
subsheaf `fM`, the kernel of the projection `M ⟶ M/fM`, receives the corestriction of
multiplication by `f`. Let `i : Z ⟶ X` be a closed immersion with ideal sheaf `I`. Suppose that `I`
kills `f`, and that over every affine open the sections of `M` killed by `f` lie in `I · M`. Then
multiplication by `f` induces `M/IM ≅ fM`, that is, `fM ≅ i_* i^* M`
(`AlgebraicGeometry.Scheme.Modules.smulImageIso`).

The typical case is a flat family `X` over a local ring `R` and a nonzero element `r` of `R`
annihilated by the maximal ideal `𝔪`: then `rM` is the pushforward of the restriction of `M` to
the special fibre (see `TauCeti.AlgebraicGeometry.SpecialFiber.SmulImage`). With the cohomology
comparison for closed immersions (`TauCeti.AlgebraicGeometry.cohomologyPushforwardIso`), this
identifies the group `H¹(X, rL)` of obstructions to lifting a trivialization of a line bundle `L`
from `L/rL` to `L` with `H¹` of `L` on the special fibre, as in the infinitesimal step of the
theorem of the cube.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_pushforward_map_pullback_map_smulImageLift`:
  `i_* i^*` of the corestriction `M ⟶ fM` is an isomorphism.
* `AlgebraicGeometry.Scheme.Modules.smulImageIso`: the isomorphism `fM ≅ i_* i^* M`, and
  `AlgebraicGeometry.Scheme.Modules.smulImageLift_comp_smulImageIso_hom`: it sends `f s` to the
  restriction of `s` to `Z`.
* `AlgebraicGeometry.Scheme.Modules.smulImageLift_app_surjective`: over an affine open, the
  sections of `fM` are the multiples `f s` of sections of `M`.

## References

* D. Mumford, *Abelian varieties*, §10, proof of the theorem of the cube.
* The Stacks Project, Lemma 0BF3 and Theorem 0BF4.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (f : Γ(X, ⊤))

/-- Multiplication by a global function `f`, corestricted to the subsheaf `fM`, the kernel of the
projection `M ⟶ M/fM`. -/
def smulImageLift : M ⟶ kernel (cokernel.π (M.globalSectionsSmul f)) :=
  kernel.lift _ (M.globalSectionsSmul f) (cokernel.condition _)

@[reassoc (attr := simp)]
lemma smulImageLift_ι :
    M.smulImageLift f ≫ kernel.ι (cokernel.π (M.globalSectionsSmul f)) = M.globalSectionsSmul f :=
  kernel.lift_ι _ _ _

/-- On sections, `M ⟶ fM ⟶ M` is multiplication by the restriction of `f`. -/
lemma kernel_ι_app_smulImageLift_app (U : X.Opens) (s : Γ(M, U)) :
    (kernel.ι (cokernel.π (M.globalSectionsSmul f))).app U ((M.smulImageLift f).app U s) =
      X.presheaf.map U.leTop.op f • s := by
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, smulImageLift_ι, globalSectionsSmul_app]
  exact M.smul_apply _ s

/-- The inclusion `fM ⟶ M` is injective on sections. -/
private lemma kernel_ι_app_injective (U : X.Opens) :
    Function.Injective ((kernel.ι (cokernel.π (M.globalSectionsSmul f))).app U) :=
  (ModuleCat.mono_iff_injective ((sectionsFunctor U).map
    (kernel.ι (cokernel.π (M.globalSectionsSmul f))))).mp inferInstance

variable [M.IsQuasicoherent]

/-- Over an affine open, every section of `fM` is `f` times a section of `M`. -/
lemma smulImageLift_app_surjective {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective ((M.smulImageLift f).app U) := by
  intro k
  let g := M.globalSectionsSmul f
  have hk : (cokernel.π g).app U ((kernel.ι (cokernel.π g)).app U k) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition, Hom.zero_app]
    rfl
  -- Over an affine open the sections of `M/fM` are the quotient of `Γ(M, U)` by `f Γ(M, U)`.
  have hq := (sectionsCokernelEquiv_π_app g hU _).symm.trans
    ((congrArg (sectionsCokernelEquiv g hU) hk).trans (map_zero _))
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
  refine ⟨s, kernel_ι_app_injective M f U ?_⟩
  have h : (M.smulImageLift f ≫ kernel.ι (cokernel.π g)).app U = g.app U := by
    rw [smulImageLift_ι]
  exact (ConcreteCategory.congr_hom h s).trans hs

/-- If an ideal of functions over an affine open `U` kills the restriction of `f`, it kills the
sections of `fM` over `U`. -/
lemma le_annihilator_smulImage {U : X.Opens} (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (hJ : J ≤ (Ideal.span {X.presheaf.map U.leTop.op f}).annihilator) :
    J ≤ Module.annihilator Γ(X, U) Γ(kernel (cokernel.π (M.globalSectionsSmul f)), U) := by
  intro a ha
  refine Module.mem_annihilator.mpr fun k ↦ ?_
  obtain ⟨s, rfl⟩ := M.smulImageLift_app_surjective f hU k
  have ha' := (Submodule.mem_annihilator_span_singleton _ _).mp (hJ ha)
  refine kernel_ι_app_injective M f U ?_
  rw [Hom.app_smul, kernel_ι_app_smulImageLift_app, smul_smul, ← smul_eq_mul, ha', zero_smul,
    map_zero]

variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {M f}

/-- **Multiples of `M` as modules on a closed subscheme.** Let `i : Z ⟶ X` be a closed immersion
whose ideal sheaf `I` kills `f`, and suppose that over every affine open the sections of `M`
killed by `f` lie in `I · M`. Then `i_* i^*` of the corestriction `M ⟶ fM` of multiplication by
`f` is an isomorphism. -/
theorem isIso_pushforward_map_pullback_map_smulImageLift
    (hf : ∀ U : X.affineOpens,
      i.ker.ideal U ≤ (Ideal.span {X.presheaf.map U.val.leTop.op f}).annihilator)
    (hM : ∀ U : X.affineOpens,
      Submodule.torsionBy Γ(X, U) Γ(M, U) (X.presheaf.map U.val.leTop.op f) ≤
        i.ker.ideal U • ⊤) :
    IsIso ((pushforward i).map ((pullback i).map (M.smulImageLift f))) := by
  let K := kernel (cokernel.π (M.globalSectionsSmul f))
  let η := (pullbackPushforwardAdjunction i).unit
  let ηK : K ⟶ (pushforward i).obj ((pullback i).obj K) := η.app K
  let ηM : M ⟶ (pushforward i).obj ((pullback i).obj M) := η.app M
  -- `fM` is killed by `I`, so it is the pushforward of its restriction to `Z`.
  have hK : IsIso ηK := isIso_unit_app_of_ker_ideal_le_annihilator i K fun U ↦
    M.le_annihilator_smulImage f U.property (hf U)
  refine Hom.isIso_of_bijective_app (M := (pushforward i).obj ((pullback i).obj M))
    (N := (pushforward i).obj ((pullback i).obj K)) _ (U := fun U : X.affineOpens ↦ U.val)
    (fun U ↦ U.property) (iSup_affineOpens_eq_top X) fun U ↦ ?_
  let T := ((pushforward i).map ((pullback i).map (M.smulImageLift f))).app U.val
  -- `T` restricts `f s` to `Z` once `s` is restricted, by naturality of the unit.
  have hT (s : Γ(M, U.val)) : T (ηM.app U.val s) = ηK.app U.val
      ((M.smulImageLift f).app U.val s) := by
    have h := congrArg (fun φ ↦ φ.app U.val) (η.naturality (M.smulImageLift f))
    simp only [Functor.id_map, Functor.comp_map, Hom.comp_app] at h
    exact (ConcreteCategory.congr_hom h s).symm
  have : IsIso (ηK.app U.val) := Hom.isIso_iff_isIso_app.mp hK U.val
  have hηK : Function.Bijective (ConcreteCategory.hom (ηK.app U.val)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp this
  -- Every section of `i^* M` over `i⁻¹ U` is the restriction of a section of `M`.
  have hηM : Function.Surjective (ConcreteCategory.hom (ηM.app U.val)) := by
    intro y
    obtain ⟨s, hs⟩ := i.pullbackSections_surjective_of_isClosedImmersion M U.property y
    exact ⟨s, (i.pullbackSections_apply M U.val s).symm.trans hs⟩
  refine ⟨(injective_iff_map_eq_zero (ConcreteCategory.hom T)).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hηM x
    rw [hT, ← map_zero (ConcreteCategory.hom (ηK.app U.val))] at hx
    have hs : X.presheaf.map U.val.leTop.op f • s = 0 := by
      rw [← kernel_ι_app_smulImageLift_app, hηK.1 hx, map_zero]
    -- `s` lies in `I · M`, and `I` kills the sections of `i_* i^* M`.
    refine Submodule.smul_induction_on (hM U (Submodule.mem_torsionBy_iff _ _ |>.mpr hs))
      (fun a ha t _ ↦ ?_) fun t t' ht ht' ↦ by rw [map_add, ht, ht', add_zero]
    rw [Hom.app_smul]
    exact Module.mem_annihilator.mp
      (i.ker_ideal_le_annihilator_pushforward ((pullback i).obj M) U ha) _
  · obtain ⟨k, rfl⟩ := hηK.2 y
    obtain ⟨s, rfl⟩ := M.smulImageLift_app_surjective f U.property k
    exact ⟨_, hT s⟩

/-- **Multiples of `M` as modules on a closed subscheme.** Under the hypotheses of
`isIso_pushforward_map_pullback_map_smulImageLift`, multiplication by `f` identifies `M/IM` with
`fM`, that is, `fM ≅ i_* i^* M`. -/
def smulImageIso
    (hf : ∀ U : X.affineOpens,
      i.ker.ideal U ≤ (Ideal.span {X.presheaf.map U.val.leTop.op f}).annihilator)
    (hM : ∀ U : X.affineOpens,
      Submodule.torsionBy Γ(X, U) Γ(M, U) (X.presheaf.map U.val.leTop.op f) ≤
        i.ker.ideal U • ⊤) :
    kernel (cokernel.π (M.globalSectionsSmul f)) ≅ (pushforward i).obj ((pullback i).obj M) :=
  have := isIso_unit_app_of_ker_ideal_le_annihilator i
    (kernel (cokernel.π (M.globalSectionsSmul f))) fun U ↦
    M.le_annihilator_smulImage f U.property (hf U)
  have := isIso_pushforward_map_pullback_map_smulImageLift i hf hM
  asIso ((pullbackPushforwardAdjunction i).unit.app (kernel (cokernel.π (M.globalSectionsSmul f))))
    ≪≫
    (asIso ((pushforward i).map ((pullback i).map (M.smulImageLift f)))).symm

/-- The isomorphism `fM ≅ i_* i^* M` sends `f s` to the restriction of `s` to `Z`. -/
@[reassoc (attr := simp)]
theorem smulImageLift_comp_smulImageIso_hom
    (hf : ∀ U : X.affineOpens,
      i.ker.ideal U ≤ (Ideal.span {X.presheaf.map U.val.leTop.op f}).annihilator)
    (hM : ∀ U : X.affineOpens,
      Submodule.torsionBy Γ(X, U) Γ(M, U) (X.presheaf.map U.val.leTop.op f) ≤
        i.ker.ideal U • ⊤) :
    M.smulImageLift f ≫ (smulImageIso i hf hM).hom =
      (pullbackPushforwardAdjunction i).unit.app M := by
  have := isIso_pushforward_map_pullback_map_smulImageLift i hf hM
  have h := (pullbackPushforwardAdjunction i).unit.naturality (M.smulImageLift f)
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [smulImageIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, ← Category.assoc, h,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The inverse of `fM ≅ i_* i^* M` sends the restriction of `s` to `Z` to `f s`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_smulImageIso_inv
    (hf : ∀ U : X.affineOpens,
      i.ker.ideal U ≤ (Ideal.span {X.presheaf.map U.val.leTop.op f}).annihilator)
    (hM : ∀ U : X.affineOpens,
      Submodule.torsionBy Γ(X, U) Γ(M, U) (X.presheaf.map U.val.leTop.op f) ≤
        i.ker.ideal U • ⊤) :
    (pullbackPushforwardAdjunction i).unit.app M ≫ (smulImageIso i hf hM).inv =
      M.smulImageLift f := by
  rw [← smulImageLift_comp_smulImageIso_hom i hf hM, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end AlgebraicGeometry.Scheme.Modules
