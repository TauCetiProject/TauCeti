/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Solvable.Extension
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# Extensions by a torus

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups of finite type over a field. If
`N` and `Q` are tori, then so is `G`: as an extension of reductive groups it is reductive, and it is
solvable. Hence, for a faithfully flat homomorphism whose kernel is a torus, a closed subgroup of
the target is a torus exactly when its inverse image is one.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.ofHopfIdeal`: a closed subgroup which is a torus, such as the kernel
  of a z-extension, as an object of the category of tori.
* `TauCeti.TorusCommHopfAlgCat.quotientMap` and `TauCeti.TorusCommHopfAlgCat.kernelι`: the maps
  between tori induced by a homomorphism, and the inclusion of the kernel into a torus.

## Main results

* `TauCeti.torusCommHopfAlgProperty.quotient_kernelHopfIdeal`: if the first term of a short exact
  sequence is a torus, then so is the kernel of the second map.
* `TauCeti.torusCommHopfAlgProperty.of_isShortExact`: an extension of a torus by a torus is a torus.
* `TauCeti.HopfIdeal.torusCommHopfAlgProperty_quotient_map_iff`: a closed subgroup is a torus
  exactly when its inverse image is.
* `TauCeti.TorusCommHopfAlgCat.isShortExact_quotientMap_kernelι`: a torus, its inverse image and
  the kernel form a short exact sequence.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 17.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- A closed subgroup which is a torus, as an object of the category of tori. -/
@[expose]
noncomputable def TorusCommHopfAlgCat.ofHopfIdeal {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    TorusCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.quotient H I, hI⟩

/-- In a short exact sequence `1 → N → G → Q → 1` with `N` a torus, the kernel of `G → Q` is a
torus, because it is isomorphic to `N`. -/
theorem torusCommHopfAlgProperty.quotient_kernelHopfIdeal {Q : _root_.CommHopfAlgCat.{u} k}
    {G N : FiniteTypeCommHopfAlgCat.{u, u} k} {p : Q ⟶ G.obj} {i : G.obj ⟶ N.obj}
    (hN : torusCommHopfAlgProperty k N) (h : CommHopfAlgCat.IsShortExact p i) :
    torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p)) :=
  (torusCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _ h.kernelIso.symm) hN

/-- **An extension of a torus by a torus is a torus.** -/
theorem torusCommHopfAlgProperty.of_isShortExact {Q G N : FiniteTypeCommHopfAlgCat.{u, u} k}
    {p : Q.obj ⟶ G.obj} {i : G.obj ⟶ N.obj} (h : CommHopfAlgCat.IsShortExact p i)
    (hQ : torusCommHopfAlgProperty k Q) (hN : torusCommHopfAlgProperty k N) :
    torusCommHopfAlgProperty k G := by
  have : Coalgebra.IsCocomm k Q.obj := hQ.isCocomm k _
  have hK := hN.quotient_kernelHopfIdeal h
  have : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.kernelHopfIdeal p)) :=
    hK.isCocomm k _
  exact (reductiveCommHopfAlgProperty.of_isShortExact h hQ.reductive
    hN.reductive).torus_of_geometricallySolvable <|
      geometricallySolvablePointsCommHopfAlgProperty_of_kernel k p
        (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _)
        (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _)

/-- Let `Spec K → Spec H` be faithfully flat with a torus as kernel. A closed subgroup of `Spec H`
is a torus exactly when its inverse image in `Spec K` is a torus. -/
theorem HopfIdeal.torusCommHopfAlgProperty_quotient_map_iff
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K}
    (hf : f.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom)))
    {J : HopfIdeal k H.obj} :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K (J.map f.hom.hom)) ↔
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) := by
  have h := CommHopfAlgCat.isShortExact_quotientMap f.hom hf J
  refine ⟨fun hJ ↦ hJ.of_injective (ObjectProperty.homMk (CommHopfAlgCat.quotientMap J
    (J.map f.hom.hom) f.hom le_rfl)) h.faithfullyFlat.injective, fun hJ ↦ ?_⟩
  exact .of_isShortExact (Q := FiniteTypeCommHopfAlgCat.quotient H J)
    (G := FiniteTypeCommHopfAlgCat.quotient K (J.map f.hom.hom))
    (N := FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom)) h hJ hker

namespace TorusCommHopfAlgCat

variable {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K} {J : HopfIdeal k H.obj}
  {I : HopfIdeal k K.obj} (hf : f.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
  (hker : torusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom)))
  (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
  (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))

/-- Let `I` and `J` cut out tori of `Spec K` and `Spec H`, and let `f` be the coordinate map of a
homomorphism `Spec K → Spec H` which maps the first torus to the second. This is the coordinate map
of the homomorphism between the tori. -/
noncomputable def quotientMap (h : J.map f.hom.hom ≤ I) :
    ofHopfIdeal hJ ⟶ ofHopfIdeal hI :=
  ObjectProperty.homMk (ObjectProperty.homMk (CommHopfAlgCat.quotientMap J I f.hom h))

/-- The Hopf algebra morphism underlying `quotientMap` is the one induced by `f` on the
quotients. -/
@[simp]
theorem hom_hom_quotientMap (h : J.map f.hom.hom ≤ I) :
    (quotientMap hJ hI h).hom.hom = CommHopfAlgCat.quotientMap J I f.hom h :=
  (rfl)

/-- The coordinate map of the inclusion of the kernel of `Spec K → Spec H` into a torus of `Spec K`
which contains it. -/
noncomputable def kernelι (h : I ≤ CommHopfAlgCat.kernelHopfIdeal f.hom) :
    ofHopfIdeal hI ⟶ ofHopfIdeal hker :=
  ObjectProperty.homMk (ObjectProperty.homMk (CommHopfAlgCat.liftQuotient I
    (CommHopfAlgCat.mkQuotient K.obj (CommHopfAlgCat.kernelHopfIdeal f.hom))
    ((HopfIdeal.toIdeal_le_toIdeal.mpr h).trans_eq (CommHopfAlgCat.mkQuotient_ker _ _).symm)))

/-- The Hopf algebra morphism underlying `kernelι` is the factorization of the coordinate map of
the inclusion of the kernel into `Spec K` through the coordinate ring of the torus. -/
@[simp]
theorem hom_hom_kernelι (h : I ≤ CommHopfAlgCat.kernelHopfIdeal f.hom) :
    (kernelι hker hI h).hom.hom = CommHopfAlgCat.liftQuotient I
      (CommHopfAlgCat.mkQuotient K.obj (CommHopfAlgCat.kernelHopfIdeal f.hom))
      ((HopfIdeal.toIdeal_le_toIdeal.mpr h).trans_eq (CommHopfAlgCat.mkQuotient_ker _ _).symm) :=
  (rfl)

include hf in
/-- **The inverse image `Tt` of a torus `T` under a faithfully flat homomorphism whose kernel `Z` is
a torus gives a short exact sequence of tori** `1 → Z → Tt → T → 1`. -/
theorem isShortExact_quotientMap_kernelι (h : J.map f.hom.hom = I) :
    CommHopfAlgCat.IsShortExact (quotientMap hJ hI h.le).hom.hom
      (kernelι hker hI (CommHopfAlgCat.le_kernelHopfIdeal_of_le_map h.ge)).hom.hom := by
  rw [hom_hom_quotientMap, hom_hom_kernelι]
  exact CommHopfAlgCat.isShortExact_quotientMap_of_map_eq hf h

end TorusCommHopfAlgCat

end TauCeti
