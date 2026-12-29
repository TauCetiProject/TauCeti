/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Grp
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Frobenius.FixedPoints
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Section
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Étaleness of the Lang map

For a commutative group scheme over a finite field, the Lang map is formally étale.
On a square-zero thickening the Frobenius of a point is determined by its reduction,
so prescribing the Lang image determines a unique lift. The same holds for `F ≫ ψ − id`, for every
endomorphism `ψ` of the group, where `F` is Frobenius; this includes `F ^ n − id`, the Lang map of
the `q ^ n`-power Frobenius. In particular, for a group
scheme locally of finite presentation over the field, the Lang map and its fibre over
the identity are étale. The kernel is the disjoint union of copies of the base
indexed by the rational points of the group. When the group is of finite type, the kernel of
`F ≫ ψ − id` is finite over the field for every `ψ`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), §1.1.3.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme MonObj
open scoped CategoryTheory.Obj

namespace TauCeti.GroupScheme

universe u

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a) (G : CommGrp (Over (Spec (CommRingCat.of k))))

/-- For every endomorphism `ψ` of a commutative group scheme `G` over a finite field, the
endomorphism `F ≫ ψ − id` of `G` is formally étale, without any finiteness assumption on `G`; here
`F` is the `q`-power Frobenius. The Lang map is the case `ψ = id`, and `F ^ n − id` the case
`ψ = F ^ (n - 1)`. -/
theorem formallyEtale_qPowerFrobeniusCommGrpHom_comp_sub_id (ψ : G ⟶ G) :
    AlgebraicGeometry.FormallyEtale
      (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G).hom.hom.hom.left := by
  rw [qPowerFrobeniusCommGrpHom_comp_sub_id_hom_hom_hom]
  -- The underlying object of `(CommGrp.forget₂Grp _).obj G` is `G.X`, with the same group
  -- structure, by definition of the forgetful functor.
  exact formallyEtale_inv_mul_qPowerFrobeniusOver_comp k a ha ((CommGrp.forget₂Grp _).obj G)
    ψ.hom.hom.hom

/-- For every endomorphism `ψ` of a commutative group scheme `G` locally of finite presentation
over a finite field, the endomorphism `F ≫ ψ − id` of `G` is étale, where `F` is the `q`-power
Frobenius. -/
theorem etale_qPowerFrobeniusCommGrpHom_comp_sub_id [LocallyOfFinitePresentation G.X.hom]
    (ψ : G ⟶ G) : Etale (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G).hom.hom.hom.left := by
  rw [qPowerFrobeniusCommGrpHom_comp_sub_id_hom_hom_hom]
  -- As above, the underlying object of `(CommGrp.forget₂Grp _).obj G` is `G.X` by definition.
  have : LocallyOfFinitePresentation ((CommGrp.forget₂Grp _).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation G.X.hom)
  exact etale_inv_mul_qPowerFrobeniusOver_comp k a ha ((CommGrp.forget₂Grp _).obj G)
    ψ.hom.hom.hom

/-- The Lang map of any commutative group scheme over a finite field is formally étale, without
any finiteness assumption on the group scheme. -/
theorem formallyEtale_langMap : AlgebraicGeometry.FormallyEtale
    (langMap k a ha G).hom.hom.hom.left := by
  simpa [langMap_def] using formallyEtale_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G (𝟙 G)

/-- The Lang map of a commutative group scheme locally of finite presentation over a finite
field is étale. -/
instance etale_langMap [LocallyOfFinitePresentation G.X.hom] :
    Etale (langMap k a ha G).hom.hom.hom.left := by
  simpa [langMap_def] using etale_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G (𝟙 G)

/-- The kernel of `F ≫ ψ − id` is étale over `k`, for every endomorphism `ψ` of a commutative group
scheme locally of finite presentation over the finite field `k`. -/
instance etale_kernel_qPowerFrobeniusCommGrpHom_comp_sub_id [LocallyOfFinitePresentation G.X.hom]
    (ψ : G ⟶ G) :
    Etale (kernel ((CommGrp.forget₂Grp _).map
      (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G))).X.hom :=
  Grp.etale_kernel_hom _ (etale_qPowerFrobeniusCommGrpHom_comp_sub_id k a ha G ψ)

/-- The kernel of `F ≫ ψ − id` is finite over `k`, for every endomorphism `ψ` of a commutative group
scheme of finite type over the finite field `k`. -/
instance isFinite_kernel_qPowerFrobeniusCommGrpHom_comp_sub_id [QuasiCompact G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (ψ : G ⟶ G) :
    IsFinite (kernel ((CommGrp.forget₂Grp _).map
      (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G))).X.hom := by
  -- The kernel is étale and closed in `G`, so it is quasi-compact and quasi-finite over a field.
  let f := (CommGrp.forget₂Grp _).map (qPowerFrobeniusCommGrpHom k a ha G ≫ ψ - 𝟙 G)
  have := isClosedImmersion_kernel_ι_hom_hom_left f
  have : QuasiCompact ((CommGrp.forget₂Grp _).obj G).X.hom := inferInstanceAs (QuasiCompact G.X.hom)
  have : QuasiCompact (kernel f).X.hom := by
    rw [← Over.w (kernel.ι f).hom.hom]
    infer_instance
  exact .of_locallyQuasiFinite _

/-- The scheme-theoretic kernel of the Lang map is étale over the finite field. -/
instance etale_langKernel [LocallyOfFinitePresentation G.X.hom] :
    Etale (langKernel k a ha G).X.hom := by
  rw [langKernel_eq_kernel, langMap_def, ← Category.comp_id (qPowerFrobeniusCommGrpHom k a ha G)]
  infer_instance

/-- The disjoint union of the rational points of the group maps isomorphically to the
scheme-theoretic Lang kernel. Each component is the lift of the corresponding rational point
through the kernel inclusion. -/
theorem isIso_sigmaDesc_langKernelLift [LocallyOfFinitePresentation G.X.hom] :
    IsIso (Sigma.desc fun x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X ↦
      (langKernelLift k a ha x (by simp)).left) := by
  let H := (langKernel k a ha G).X
  let s (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X) : Spec (.of k) ⟶ H.left :=
    (langKernelLift k a ha x (by simp)).left
  have hsection (x) : s x ≫ H.hom = 𝟙 _ := Over.w (langKernelLift k a ha x (by simp))
  have hF : qPowerFrobenius k H.hom a ha = 𝟙 H.left := by
    simpa only [qPowerFrobeniusOver_left, Over.id_left] using
      congrArg (fun z ↦ z.left) (qPowerFrobeniusOver_langKernel k a ha G)
  refine (H.hom.isIso_sigmaDesc_iff_bijective_of_subsingleton s hsection default).mpr
    ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have he := (AlgebraicGeometry.left_apply_eq_iff_eq (langKernelLift k a ha x (by simp))
      (langKernelLift k a ha y (by simp)) default).mp hxy
    simpa only [langKernelLift_ι] using congrArg (· ≫ langKernelι k a ha G) he
  obtain ⟨r, hr, hrz⟩ := H.hom.exists_section_of_qPowerFrobenius_eq_id ha hF z
  let r' : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H := Over.homMk r hr
  let x := r' ≫ langKernelι k a ha G
  have h : s x = r := congrArg (fun z ↦ z.left)
    (langKernel_hom_ext k a ha (langKernelLift_ι k a ha x (by simp)))
  exact ⟨x, (congrArg (fun t ↦ t default) h).trans (hrz default)⟩

/-- The disjoint union of the rational points of the group maps to the scheme-theoretic Lang
kernel over `Spec k`: composed with the structure morphism of the kernel, it is the codiagonal of
the copies of `Spec k`. -/
theorem sigmaDesc_langKernelLift_comp_hom :
    (Sigma.desc fun x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X ↦
      (langKernelLift k a ha x (by simp)).left) ≫ (langKernel k a ha G).X.hom =
      Sigma.desc fun _ ↦ 𝟙 (Spec (CommRingCat.of k)) := by
  refine Sigma.hom_ext _ _ fun x ↦ ?_
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
  exact (Over.w (langKernelLift k a ha x (by simp))).trans Over.tensorUnit_hom

/-- The Lang kernel of a finite-type commutative group scheme over a finite field is finite. -/
instance isFinite_langKernel [QuasiCompact G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    IsFinite (langKernel k a ha G).X.hom := by
  rw [langKernel_eq_kernel, langMap_def, ← Category.comp_id (qPowerFrobeniusCommGrpHom k a ha G)]
  infer_instance

end TauCeti.GroupScheme
