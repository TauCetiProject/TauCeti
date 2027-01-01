/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.Reductive.Extension
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Solvable.Extension
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# Extensions by a torus and maximal tori

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups of finite type over a field. If
`N` and `Q` are tori, then so is `G`: as an extension of reductive groups it is reductive, and it is
solvable.

Let now `p : G → G'` be a faithfully flat homomorphism whose kernel is a torus. Then a closed
subgroup of `G'` is a torus exactly when its inverse image in `G` is one, and the same holds for
maximal tori. Every maximal torus of `G` is the inverse image of its image, because its product with
the kernel is a torus. So the maximal tori of `G` and of `G'` correspond to each other. Neither `G`
nor `G'` has to be smooth or connected.

In Hopf coordinates arrows reverse: `p` is a morphism `f : O(G') ⟶ O(G)`, the inverse image of the
closed subgroup cut out by a Hopf ideal `J` is cut out by `J.map f`, and the image of the closed
subgroup cut out by `I` is cut out by `I.comap f`.

## Main results

* `TauCeti.torusCommHopfAlgProperty.of_isShortExact`: an extension of a torus by a torus is a torus.
* `TauCeti.HopfIdeal.torusCommHopfAlgProperty_quotient_map_iff`: a closed subgroup is a torus
  exactly when its inverse image is.
* `TauCeti.HopfIdeal.isMaximalTorus_map_iff`: the same for maximal tori.
* `TauCeti.HopfIdeal.IsMaximalTorus.map_comap`: a maximal torus is the inverse image of its image.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 17.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- **An extension of a torus by a torus is a torus.** -/
theorem torusCommHopfAlgProperty.of_isShortExact {Q G N : FiniteTypeCommHopfAlgCat.{u, u} k}
    {p : Q.obj ⟶ G.obj} {i : G.obj ⟶ N.obj} (h : CommHopfAlgCat.IsShortExact p i)
    (hQ : torusCommHopfAlgProperty k Q) (hN : torusCommHopfAlgProperty k N) :
    torusCommHopfAlgProperty k G := by
  have : Coalgebra.IsCocomm k Q.obj := hQ.isCocomm k _
  have hK := (torusCommHopfAlgProperty k).prop_of_iso (Y := FiniteTypeCommHopfAlgCat.quotient G
    (CommHopfAlgCat.kernelHopfIdeal p)) (ObjectProperty.isoMk _ h.kernelIso.symm) hN
  have : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.kernelHopfIdeal p)) :=
    hK.isCocomm k _
  exact (reductiveCommHopfAlgProperty.of_isShortExact h hQ.reductive
    hN.reductive).torus_of_geometricallySolvable <|
      geometricallySolvablePointsCommHopfAlgProperty_of_kernel k p
        (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _)
        (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _)

namespace HopfIdeal

variable {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K}
  (hf : f.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
  (hker : torusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom)))

include hf hker

/-- Let `Spec K → Spec H` be faithfully flat with a torus as kernel. A closed subgroup of `Spec H`
is a torus exactly when its inverse image in `Spec K` is a torus. -/
theorem torusCommHopfAlgProperty_quotient_map_iff {J : HopfIdeal k H.obj} :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K (J.map f.hom.hom)) ↔
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) := by
  have h := CommHopfAlgCat.isShortExact_quotientMap f.hom hf J
  refine ⟨fun hJ ↦ hJ.of_injective (ObjectProperty.homMk (CommHopfAlgCat.quotientMap J
    (J.map f.hom.hom) f.hom le_rfl)) h.faithfullyFlat.injective, fun hJ ↦ ?_⟩
  exact .of_isShortExact (Q := FiniteTypeCommHopfAlgCat.quotient H J)
    (G := FiniteTypeCommHopfAlgCat.quotient K (J.map f.hom.hom))
    (N := FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom)) h hJ hker

/-- Let `Spec K → Spec H` be faithfully flat with a torus as kernel. **A maximal torus of `Spec K`
is the inverse image of its image** in `Spec H`. -/
theorem IsMaximalTorus.map_comap {I : HopfIdeal k K.obj} (hI : IsMaximalTorus k K.obj I) :
    (I.comap f.hom.hom).map f.hom.hom = I := by
  have hle : (I.comap f.hom.hom).map f.hom.hom ≤ I :=
    map_le_iff.2 fun x hx ↦ mem_comap.1 hx
  refine le_antisymm hle (((isMaximalTorus_iff _ _ _).mp hI).2 _ ?_ hle)
  exact (torusCommHopfAlgProperty_quotient_map_iff hf hker).2 (hI.torus.quotient_comap f)

/-- Let `Spec K → Spec H` be faithfully flat with a torus as kernel. **A closed subgroup of `Spec H`
is a maximal torus exactly when its inverse image in `Spec K` is a maximal torus.** -/
theorem isMaximalTorus_map_iff {J : HopfIdeal k H.obj} :
    IsMaximalTorus k K.obj (J.map f.hom.hom) ↔ IsMaximalTorus k H.obj J := by
  rw [isMaximalTorus_iff, isMaximalTorus_iff]
  refine and_congr (torusCommHopfAlgProperty_quotient_map_iff hf hker) ⟨fun h L hL hLJ ↦ ?_,
    fun h L hL hLJ ↦ ?_⟩
  · rw [← map_le_map_iff_of_faithfullyFlat f.hom.hom hf]
    exact h _ ((torusCommHopfAlgProperty_quotient_map_iff hf hker).2 hL) (map_mono _ hLJ)
  · have hle : L.comap f.hom.hom ≤ J := by
      rw [← map_le_map_iff_of_faithfullyFlat f.hom.hom hf]
      exact (map_le_iff.2 fun x hx ↦ mem_comap.1 hx).trans hLJ
    exact map_le_iff.2 fun x hx ↦ mem_comap.1 (h _ (hL.quotient_comap f) hle hx)

end HopfIdeal

end TauCeti
