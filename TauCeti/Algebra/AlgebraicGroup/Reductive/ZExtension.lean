/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.ShortExact
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Exact
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Derived
public import TauCeti.Algebra.AlgebraicGroup.Torus.Induced.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.Connected.Finite
import TauCeti.Algebra.AlgebraicGroup.Derived.Image
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finiteness
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Normal
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Torus.Induced.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# z-extensions of reductive groups

Let `G` be a reductive group over a field `k`. A **z-extension** of `G` is a surjective homomorphism
`Gt → G` of reductive groups whose kernel `Z` is a central induced torus and such that the derived
subgroup of `Gt` is simply connected. It replaces `G` by a group with simply connected derived
subgroup without losing rational points: an induced torus has trivial `H¹` over every
field `F` over `k`, so `Gt(F) → G(F)` is surjective, whereas a central isogeny such as
`SL₂ → PGL₂` need not be surjective on rational points.

In Hopf coordinates arrows reverse, and a z-extension is a morphism `f : O(G) ⟶ O(Gt)`. The kernel
is the closed subgroup of `Gt` cut out by `TauCeti.CommHopfAlgCat.kernelHopfIdeal f`.

## Main definitions

* `TauCeti.IsZExtension`: z-extensions.
* `TauCeti.IsZExtension.kernelTorus`: the kernel of a z-extension, as a torus.
* `TauCeti.IsZExtension.kernelι`: the coordinate map of its inclusion.
* `TauCeti.IsZExtension.derivedCover`: the coordinate map of the composite `Gt_der → Gt → G`.

## Main results

* `TauCeti.IsZExtension.of_isShortExact`: a short exact sequence `1 → Z → Gt → G → 1` with `G`
  reductive, `Z` an induced torus and simply connected derived subgroup of `Gt` gives a z-extension.
  Reductivity of `Gt` and centrality of `Z` are automatic.
* `TauCeti.IsZExtension.mapDomain_surjective`: `Gt(F) → G(F)` is surjective for every field `F` over
  `k`.
* `TauCeti.IsZExtension.subsingleton_nonabelianH1_kernelTorus`: the first Galois cohomology of
  the kernel is trivial over every field `F` over `k`.
* `TauCeti.IsZExtension.galoisH1Map_eq_one_iff`: a class of `H¹(k, Z)` that becomes trivial in
  `H¹(k, Gt)` is the image of a rational point of `G` under the connecting map.
* `TauCeti.IsZExtension.range_map_kernelι_le_center`: the points of `Z` are central in those of
  `Gt`.
* `TauCeti.IsZExtension.isShortExact_abelianizationι_derivedCover`: if `Gt_der → G` is a closed
  immersion, then `1 → Gt_der → G → G^ab → 1` is exact.
* `TauCeti.IsZExtension.subsingleton_galoisPoints_derived_of_isCocomm`: if `G` is commutative, then
  `Gt_der` has only one point over any value algebra.
* `TauCeti.isZExtension_iso_iff`: invariance under isomorphisms of `G` and `Gt`.
* `TauCeti.isZExtension_id_iff`: the identity of `G` is a z-extension exactly when `G` is reductive
  with simply connected derived subgroup.
* `TauCeti.IsZExtension.of_isShortExact_torus`: a surjection of tori with induced kernel is a
  z-extension.
* `TauCeti.IsZExtension.isIso_of_isIsogeny`: a z-extension with finite kernel is an isomorphism.

## References

* R. E. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982),
  785–806, §1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w

variable {k : Type u} [Field k] {G Gt : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **z-extensions.** A morphism `f : O(G) ⟶ O(Gt)` of coordinate Hopf algebras is a z-extension if
`G` and `Gt` are reductive, the derived subgroup of `Gt` is simply connected, `Gt → G` is faithfully
flat, and its kernel is a central subgroup which is an induced torus. -/
structure IsZExtension (f : G ⟶ Gt) : Prop where
  /-- The group `G` is reductive. -/
  reductive_base : reductiveCommHopfAlgProperty k G
  /-- The group `Gt` is reductive. -/
  reductive_cover : reductiveCommHopfAlgProperty k Gt
  /-- The derived subgroup of `Gt` is simply connected. -/
  derivedSimplyConnected : derivedSimplyConnectedCommHopfAlgProperty k Gt
  /-- The map `Gt → G` is faithfully flat. -/
  faithfullyFlat : f.hom.hom.toAlgHom.toRingHom.FaithfullyFlat
  /-- The kernel of `Gt → G` is central. -/
  isCentral_kernel : (CommHopfAlgCat.kernelHopfIdeal f.hom).IsCentral
  /-- The kernel of `Gt → G` is an induced torus. -/
  exists_isInduced_kernel : ∃ h : torusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient Gt (CommHopfAlgCat.kernelHopfIdeal f.hom)),
      TorusCommHopfAlgCat.IsInduced ⟨_, h⟩

namespace IsZExtension

/-- **A short exact sequence `1 → Z → Gt → G → 1` with `G` reductive and `Z` an induced torus gives
a z-extension** as soon as the derived subgroup of `Gt` is simply connected. The group `Gt` is
reductive as an extension of reductive groups, and the torus `Z` is central because it is normal in
the connected group `Gt`. -/
theorem of_isShortExact {f : G ⟶ Gt} {Z : TorusCommHopfAlgCat k} {i : Gt.obj ⟶ Z.obj.obj}
    (h : CommHopfAlgCat.IsShortExact f.hom i) (hG : reductiveCommHopfAlgProperty k G)
    (hZ : Z.IsInduced) (hsc : derivedSimplyConnectedCommHopfAlgProperty k Gt) :
    IsZExtension f := by
  have hGt : reductiveCommHopfAlgProperty k Gt := .of_isShortExact h hG Z.property.reductive
  let e : Z.obj ≅
      FiniteTypeCommHopfAlgCat.quotient Gt (CommHopfAlgCat.kernelHopfIdeal f.hom) :=
    ObjectProperty.isoMk _ h.kernelIso.symm
  have hK := (torusCommHopfAlgProperty k).prop_of_iso e Z.property
  let _ : Algebra.Smooth k Gt := hGt.smooth
  exact ⟨hG, hGt, hsc, h.faithfullyFlat,
    (CommHopfAlgCat.isNormal_kernelHopfIdeal f.hom).isCentral_of_multiplicativeType
      hGt.geometricallyConnected hK.multiplicativeType, hK, hZ.of_iso (ObjectProperty.isoMk _ e)⟩

variable {f : G ⟶ Gt} (h : IsZExtension f)

/-- The kernel `Z` of a z-extension `Gt → G`, as a torus. -/
noncomputable def kernelTorus : TorusCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.quotient Gt (CommHopfAlgCat.kernelHopfIdeal f.hom),
    h.exists_isInduced_kernel.choose⟩

/-- The coordinate Hopf algebra of the kernel of a z-extension is the quotient by the kernel Hopf
ideal. -/
@[simp]
theorem kernelTorus_obj : h.kernelTorus.obj =
    FiniteTypeCommHopfAlgCat.quotient Gt (CommHopfAlgCat.kernelHopfIdeal f.hom) :=
  (rfl)

/-- The kernel of a z-extension is an induced torus. -/
theorem isInduced_kernelTorus : h.kernelTorus.IsInduced :=
  h.exists_isInduced_kernel.choose_spec

/-- The coordinate map of the inclusion of the kernel `Z → Gt` of a z-extension. -/
noncomputable def kernelι : Gt.obj ⟶ h.kernelTorus.obj.obj :=
  CommHopfAlgCat.mkQuotient Gt.obj (CommHopfAlgCat.kernelHopfIdeal f.hom)

/-- The coordinate map of the inclusion of the kernel of a z-extension is the quotient map by the
kernel Hopf ideal, followed by the presentation `kernelTorus_obj` of the kernel. -/
theorem kernelι_def : h.kernelι =
    CommHopfAlgCat.mkQuotient Gt.obj (CommHopfAlgCat.kernelHopfIdeal f.hom) ≫
      eqToHom (congrArg (·.obj) h.kernelTorus_obj.symm) := by
  -- `kernelTorus_obj` holds by definition, so the `eqToHom` is an identity morphism.
  exact (Category.comp_id _).symm

/-- Under the presentation `kernelTorus_obj` of the kernel of a z-extension, the coordinate map of
its inclusion is the quotient map by the kernel Hopf ideal. -/
@[reassoc (attr := simp)]
theorem kernelι_comp_eqToHom :
    h.kernelι ≫ eqToHom (congrArg (·.obj) h.kernelTorus_obj) =
      CommHopfAlgCat.mkQuotient Gt.obj (CommHopfAlgCat.kernelHopfIdeal f.hom) := by
  simp [kernelι_def]

/-- A z-extension is a short exact sequence `1 → Z → Gt → G → 1`. -/
theorem isShortExact : CommHopfAlgCat.IsShortExact f.hom h.kernelι :=
  CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f.hom h.faithfullyFlat

/-- The coordinate map of the composite `Gt_der → Gt → G` of a z-extension. Its image is the derived
subgroup of `G`, and it is the simply connected cover of that subgroup. -/
noncomputable abbrev derivedCover (_h : IsZExtension f) : G.obj ⟶ Gt.derived.obj :=
  f.hom ≫ Gt.derivedπ

/-- The points of `Z` are central in those of `Gt`, over any value algebra. -/
theorem range_map_kernelι_le_center (L : Type w) [CommRing L] [Algebra k L] :
    (GaloisPoints.map L h.kernelι.hom).toMonoidHom.range ≤
      Subgroup.center (GaloisPoints k Gt.obj L) := by
  rintro _ ⟨z, rfl⟩
  exact _root_.CommHopfAlgCat.ker_galoisPointsMap_le_center L f.hom h.isCentral_kernel
    ((h.isShortExact.mulExact_galoisPoints L).apply_apply_eq_one z)

/-- If `Gt → G` is a closed immersion, for example the identity of `G`, then so is `Gt_der → G`. -/
theorem derivedCover_surjective_of_surjective (hf : Function.Surjective f.hom.hom) :
    Function.Surjective h.derivedCover.hom := by
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (CommHopfAlgCat.mkQuotient_surjective _ _).comp hf

/-- If `Gt_der → G` is a closed immersion, then it identifies `Gt_der` with the derived subgroup of
`G`, so the sequence `1 → Gt_der → G → G^ab → 1` is exact. -/
theorem isShortExact_abelianizationι_derivedCover (hs : Function.Surjective h.derivedCover.hom) :
    CommHopfAlgCat.IsShortExact G.abelianizationι h.derivedCover where
  faithfullyFlat := G.isShortExact_abelianizationι_derivedπ.faithfullyFlat
  surjective := hs
  ker_eq := by
    rw [← G.isShortExact_abelianizationι_derivedπ.ker_eq]
    ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem,
      ← f.hom.hom.comap_derivedDefiningIdeal_of_injective h.faithfullyFlat.injective]

/-- If `Gt_der → G` is a closed immersion and `G` is its own derived subgroup, then `Gt_der → G` is
an isomorphism. -/
theorem derivedCover_bijective_of_derivedDefiningIdeal_eq_bot
    (hs : Function.Surjective h.derivedCover.hom)
    (hG : CommHopfAlgCat.derivedDefiningIdeal (R := k) G.obj = ⊥) :
    Function.Bijective h.derivedCover.hom :=
  ⟨CommHopfAlgCat.comp_mkQuotient_derivedDefiningIdeal_injective hG _ h.faithfullyFlat.injective,
    hs⟩

include h in
/-- If `G` is commutative, for example a torus, then `Gt_der` has only one point over any value
algebra. -/
theorem subsingleton_galoisPoints_derived_of_isCocomm [Coalgebra.IsCocomm k G.obj] (L : Type w)
    [CommRing L] [Algebra k L] : Subsingleton (GaloisPoints k Gt.derived.obj L) := by
  -- `Gt_der` lies in the central subgroup `Z`, so it is commutative, and a commutative semisimple
  -- group is trivial.
  have hle := (f.hom.isCocomm_iff_kernelHopfIdeal_le_derivedDefiningIdeal
    h.faithfullyFlat.injective).1 inferInstance
  have : Coalgebra.IsCocomm k Gt.derived.obj := (h.isCentral_kernel.mono hle).isCocomm_quotient
  have hbot := (derivedSimplyConnectedCommHopfAlgProperty_iff.1
    h.derivedSimplyConnected).choose.bot_eq_augmentation_of_isCocomm
  have := AlgHom.subsingleton_withConv_of_augmentation_eq_bot (B := L) hbot.symm
  exact (GaloisPoints.equiv k _ L).symm.injective.subsingleton

/-- **The first Galois cohomology of the kernel of a z-extension is trivial**: `H¹(Gal(M/F), Z(M))`
is trivial for every field `F` over `k` and every Galois extension `M/F`. -/
theorem subsingleton_nonabelianH1_kernelTorus (F : Type v) [Field F] [Algebra k F] (M : Type w)
    [Field M] [Algebra F M] [IsGalois F M] :
    Subsingleton (NonabelianH1 Gal(M/F) (GaloisPoints F (F ⊗[k] h.kernelTorus.obj.obj) M)) :=
  h.isInduced_kernelTorus.subsingleton_nonabelianH1_baseChange F M

include h in
/-- **A z-extension is surjective on rational points**: for every field `F` over `k`, algebraic or
not, `Gt(F) → G(F)` is surjective. -/
theorem mapDomain_surjective (F : Type v) [Field F] [Algebra k F] :
    Function.Surjective (BialgHom.mapDomain (A := F) f.hom.hom) :=
  have := h.subsingleton_nonabelianH1_kernelTorus F (SeparableClosure F)
  h.isShortExact.mapDomain_surjective_of_subsingleton_galoisH1_baseChange F

/-- A class in the cohomology `H¹(k, Z)` of the kernel of a z-extension becomes trivial in
`H¹(k, Gt)` exactly when it is the image of a rational point of `G` under the connecting map. -/
theorem galoisH1Map_eq_one_iff {c : GaloisH1 k h.kernelTorus.obj.obj} :
    GaloisH1.map h.kernelι.hom c = 1 ↔ c ∈ Set.range h.isShortExact.connecting :=
  h.isShortExact.galoisH1Map_eq_one_iff

include h in
/-- **A z-extension with finite kernel is an isomorphism**: the kernel is a finite torus, hence
trivial. So a central isogeny with nontrivial kernel, such as `SL₂ → PGL₂`, is not a
z-extension. -/
theorem isIso_of_isIsogeny (hf : CommHopfAlgCat.IsIsogeny f.hom) : IsIso f := by
  let Z := CommHopfAlgCat.quotient Gt.obj (CommHopfAlgCat.kernelHopfIdeal f.hom)
  have hZ : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient Gt (CommHopfAlgCat.kernelHopfIdeal f.hom)) :=
    h.exists_isInduced_kernel.choose
  have : Module.Finite k Z :=
    (CommHopfAlgCat.finite_iff_moduleFinite_quotient_kernelHopfIdeal _ h.faithfullyFlat).1
      ((CommHopfAlgCat.isIsogeny_iff _).1 hf).1
  have : Algebra.Smooth k Z := (smoothCommHopfAlgProperty_iff _).1 (hZ.smooth k _)
  have : IsReduced Z := isReduced_of_smooth k Z
  have : ConnectedSpace (PrimeSpectrum Z) := (hZ.geometricallyConnected k _).connectedSpace
  have hker : CommHopfAlgCat.kernelHopfIdeal f.hom = HopfIdeal.augmentation k Gt.obj :=
    (HopfIdeal.augmentation_quotient_eq_bot_iff _).1
      (HopfIdeal.augmentation_eq_bot_of_moduleFinite (k := k) (H := Z))
  have : IsIso f.hom := f.hom.isIso_iff_injective_and_kernelHopfIdeal_eq_augmentation.2
    ⟨h.faithfullyFlat.injective, hker⟩
  exact (ObjectProperty.isIso_hom_iff f).1 this

include h in
/-- A z-extension remains one after replacing `G` and `Gt` by isomorphic groups. -/
theorem of_iso {G' Gt' : FiniteTypeCommHopfAlgCat.{u, u} k} (e : G ≅ G') (e' : Gt ≅ Gt') :
    IsZExtension (e.inv ≫ f ≫ e'.hom) :=
  .of_isShortExact (h.isShortExact.of_iso ((finiteTypeCommHopfAlgProperty k).ι.mapIso e)
      ((finiteTypeCommHopfAlgProperty k).ι.mapIso e') (Iso.refl _))
    ((reductiveCommHopfAlgProperty k).prop_of_iso e h.reductive_base) h.isInduced_kernelTorus
    ((derivedSimplyConnectedCommHopfAlgProperty k).prop_of_iso e' h.derivedSimplyConnected)

end IsZExtension

/-- Being a z-extension is invariant under isomorphisms of `G` and of `Gt`. In particular the
composite of a z-extension with an automorphism of `Gt` is a z-extension of `G`. -/
theorem isZExtension_iso_iff {G' Gt' : FiniteTypeCommHopfAlgCat.{u, u} k} (e : G ≅ G')
    (e' : Gt ≅ Gt') {f : G ⟶ Gt} : IsZExtension (e.inv ≫ f ≫ e'.hom) ↔ IsZExtension f :=
  ⟨fun h ↦ by simpa using h.of_iso e.symm e'.symm, fun h ↦ h.of_iso e e'⟩

/-- **The identity of `G` is a z-extension exactly when `G` is reductive with simply connected
derived subgroup.** Its kernel is trivial. -/
theorem isZExtension_id_iff :
    IsZExtension (𝟙 G) ↔
      reductiveCommHopfAlgProperty k G ∧ derivedSimplyConnectedCommHopfAlgProperty k G := by
  refine ⟨fun h ↦ ⟨h.reductive_base, h.derivedSimplyConnected⟩, fun ⟨hG, hsc⟩ ↦ ?_⟩
  have hsplit := splitTorusCommHopfAlgProperty_trivial k
  let Z : TorusCommHopfAlgCat k := ⟨_, hsplit.torus k _⟩
  refine .of_isShortExact (Z := Z) (i := _root_.CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom k G))
    ⟨?_, Bialgebra.counit_surjective, ?_⟩ hG
    (TorusCommHopfAlgCat.isInduced_of_splitTorus hsplit) hsc
  · exact _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_injective _ Function.injective_id
  · rw [CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_surjective _ Function.surjective_id,
      HopfIdeal.augmentation_toIdeal]
    -- Both sides are the kernel of the counit, bundled as an algebra map and as a bialgebra map.
    rfl

/-- **A surjection of tori with induced kernel is a z-extension**: the derived subgroup of a torus
is trivial, hence simply connected. -/
theorem IsZExtension.of_isShortExact_torus {S T Z : TorusCommHopfAlgCat k} {p : T ⟶ S} {i : S ⟶ Z}
    (h : CommHopfAlgCat.IsShortExact p.hom.hom i.hom.hom) (hZ : Z.IsInduced) :
    IsZExtension p.hom :=
  .of_isShortExact h T.property.reductive hZ
    (derivedSimplyConnectedCommHopfAlgProperty_of_isCocomm _)

end TauCeti
