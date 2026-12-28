/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.AlgebraicGeometry.Scheme.HomExt

/-!
# Vanishing on a kernel is tested at points with values in local rings

Let `f : G ⟶ H` and `g : G ⟶ K` be homomorphisms of group schemes. Then `g` vanishes on the kernel
of `f` if it vanishes on the spectra of the local rings of the kernel. Over a locally Noetherian
scheme, and for `f` locally of finite type, these local rings are Noetherian.

## Main results

* `TauCeti.GroupScheme.kernel_ι_comp_eq_zero_iff_forall_isLocalRing`: `g` vanishes on the kernel of
  `f` if and only if it kills every point with values in a local ring that `f` kills.
* `TauCeti.GroupScheme.kernel_ι_comp_eq_zero_iff_forall_isLocalRing_isNoetherianRing`: over a
  locally Noetherian base, and for `f` locally of finite type, points with values in local
  Noetherian rings are enough.

## References

* Adapted from `New.Variety.eq_zero_of_forall_local_eq_zero` and
  `New.Variety.comp_eq_zero_of_comp_isIsogeny_eq_zero` in
  `src/Lib/Shimura/AbelianScheme/IsogenyFlatness.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  which descends from https://github.com/lsernau/grh-lean. They are stated there for an isogeny of
  abelian schemes over an Artinian ring, and points with values in finite local algebras.
-/

public section

open CategoryTheory Limits MonObj AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G H K : Grp (Over S)}

/-- If `g` kills every point that is killed by `f` and has values in a local ring of the kernel of
`f`, then `g` vanishes on that kernel. -/
private theorem kernel_ι_comp_eq_zero_of_forall_stalk (f : G ⟶ H) (g : G ⟶ K)
    (h : ∀ (x : (kernel f).X.left) (s : Spec ((kernel f).X.left.presheaf.stalk x) ⟶ S)
      (y : Over.mk s ⟶ G.X), y ≫ f.hom.hom = 1 → y ≫ g.hom.hom = 1) :
    kernel.ι f ≫ g = 0 := by
  refine (kernel_ι_comp_eq_zero_iff f g).2 fun Z x hx ↦ ?_
  -- `g` is trivial on the kernel, because it is so on the spectra of the local rings of the kernel.
  have hg : (kernel.ι f).hom.hom ≫ g.hom.hom = 1 := by
    refine Over.OverMorphism.ext (Scheme.Hom.ext_of_forall_fromSpecStalk fun x ↦ ?_)
    let z : Over.mk ((kernel f).X.left.fromSpecStalk x ≫ (kernel f).X.hom) ⟶ (kernel f).X :=
      Over.homMk ((kernel f).X.left.fromSpecStalk x)
    have hz := h x _ (z ≫ (kernel.ι f).hom.hom) (by
      rw [Category.assoc, kernel_ι_comp_hom, MonObj.comp_one])
    rw [Category.assoc, ← MonObj.comp_one z] at hz
    simpa only [Over.comp_left, z, Over.homMk_left] using congrArg (fun k ↦ k.left) hz
  rw [← kernelLift_ι x hx, Category.assoc, hg, MonObj.comp_one]

/-- Let `f : G ⟶ H` and `g : G ⟶ K` be homomorphisms of group schemes over a scheme `S`. Then `g`
vanishes on the scheme-theoretic kernel of `f` if and only if it kills every point of `G` that is
killed by `f` and has values in a local ring over `S`. -/
theorem kernel_ι_comp_eq_zero_iff_forall_isLocalRing (f : G ⟶ H) (g : G ⟶ K) :
    kernel.ι f ≫ g = 0 ↔
      ∀ (B : CommRingCat.{u}) [IsLocalRing B] (s : Spec B ⟶ S) (y : Over.mk s ⟶ G.X),
        y ≫ f.hom.hom = 1 → y ≫ g.hom.hom = 1 :=
  ⟨fun h _ _ _ y ↦ (kernel_ι_comp_eq_zero_iff f g).1 h _ y,
    fun h ↦ kernel_ι_comp_eq_zero_of_forall_stalk f g fun _ ↦ h _⟩

/-- Let `f : G ⟶ H` and `g : G ⟶ K` be homomorphisms of group schemes over a locally Noetherian
scheme `S`, with `f` locally of finite type. Then `g` vanishes on the scheme-theoretic kernel of `f`
if and only if it kills every point of `G` that is killed by `f` and has values in a local
Noetherian ring over `S`. -/
theorem kernel_ι_comp_eq_zero_iff_forall_isLocalRing_isNoetherianRing [IsLocallyNoetherian S]
    (f : G ⟶ H) [LocallyOfFiniteType f.hom.hom.left] (g : G ⟶ K) :
    kernel.ι f ≫ g = 0 ↔
      ∀ (B : CommRingCat.{u}) [IsLocalRing B] [IsNoetherianRing B] (s : Spec B ⟶ S)
        (y : Over.mk s ⟶ G.X), y ≫ f.hom.hom = 1 → y ≫ g.hom.hom = 1 := by
  refine ⟨fun h _ _ _ _ y ↦ (kernel_ι_comp_eq_zero_iff f g).1 h _ y,
    fun h ↦ kernel_ι_comp_eq_zero_of_forall_stalk f g fun _ ↦ ?_⟩
  have : IsLocallyNoetherian (kernel f).X.left :=
    LocallyOfFiniteType.isLocallyNoetherian (kernel f).X.hom
  exact h _

end TauCeti.GroupScheme
