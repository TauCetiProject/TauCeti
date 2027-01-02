/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Solvable.Extension
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# Extensions by a torus

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups of finite type over a field. If
`N` and `Q` are tori, then so is `G`: as an extension of reductive groups it is reductive, and it is
solvable. Hence, for a faithfully flat homomorphism whose kernel is a torus, a closed subgroup of the
target is a torus exactly when its inverse image is one.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.ofKernel`: the kernel of a homomorphism, as an object of the category
  of tori if it is a torus.

## Main results

* `TauCeti.torusCommHopfAlgProperty.quotient_kernelHopfIdeal`: if the first term of a short exact
  sequence is a torus, then so is the kernel of the second map.
* `TauCeti.torusCommHopfAlgProperty.of_isShortExact`: an extension of a torus by a torus is a torus.
* `TauCeti.HopfIdeal.torusCommHopfAlgProperty_quotient_map_iff`: a closed subgroup is a torus
  exactly when its inverse image is.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 17.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- The kernel of a homomorphism `Spec K → Spec H` of affine groups, as a torus. -/
@[expose]
noncomputable def TorusCommHopfAlgCat.ofKernel {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K}
    (hker : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom))) :
    TorusCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom), hker⟩

/-- In a short exact sequence `1 → N → G → Q → 1` with `N` a torus, the kernel of `G → Q` is a torus,
because it is isomorphic to `N`. -/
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

end TauCeti
