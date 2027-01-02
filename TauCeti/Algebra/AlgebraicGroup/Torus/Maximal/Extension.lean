/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Extension
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient

/-!
# Maximal tori and quotients by a torus

Let `p : G → G'` be a faithfully flat homomorphism of affine groups of finite type over a field
whose kernel is a torus. A closed subgroup of `G'` is a torus exactly when its inverse image in `G`
is one (`TauCeti.HopfIdeal.torusCommHopfAlgProperty_quotient_map_iff`), and the same holds for
maximal tori, also after an extension of the base field. Every maximal torus of `G` is the inverse
image of its image, because its product with the kernel is a torus. So the maximal tori of `G` and
of `G'` correspond to each other. Neither `G` nor `G'` has to be smooth or connected.

In Hopf coordinates arrows reverse: `p` is a morphism `f : O(G') ⟶ O(G)`, the inverse image of the
closed subgroup cut out by a Hopf ideal `J` is cut out by `J.map f`, and the image of the closed
subgroup cut out by `I` is cut out by `I.comap f`.

## Main results

* `TauCeti.HopfIdeal.isMaximalTorus_map_iff`: a closed subgroup is a maximal torus exactly when its
  inverse image is.
* `TauCeti.HopfIdeal.isMaximalTorus_baseChange_map_iff`: the same after an extension of the base
  field.
* `TauCeti.HopfIdeal.IsMaximalTorus.map_comap`: a maximal torus is the inverse image of its image.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 17.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

namespace HopfIdeal

variable {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K}
  (hf : f.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
  (hker : torusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom)))

include hf hker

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

/-- Let `Spec K → Spec H` be faithfully flat with a torus as kernel, and let `L` be an extension of
the base field. A closed subgroup of `Spec H` becomes a maximal torus over `L` exactly when its
inverse image in `Spec K` does. -/
theorem isMaximalTorus_baseChange_map_iff (L : Type u) [Field L] [Algebra k L]
    {J : HopfIdeal k H.obj} :
    IsMaximalTorus L (FiniteTypeCommHopfAlgCat.baseChange (K := L) K).obj
        (CommHopfAlgCat.baseChangeHopfIdeal (K := L) (J.map f.hom.hom)) ↔
      IsMaximalTorus L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H).obj
        (CommHopfAlgCat.baseChangeHopfIdeal (K := L) J) := by
  have h := (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f.hom hf).baseChange L
  rw [CommHopfAlgCat.baseChangeHopfIdeal_map]
  exact isMaximalTorus_map_iff
    (H := FiniteTypeCommHopfAlgCat.baseChange (K := L) H)
    (K := FiniteTypeCommHopfAlgCat.baseChange (K := L) K)
    (f := ObjectProperty.homMk (CommHopfAlgCat.baseChangeMap (K := L) f.hom)) h.faithfullyFlat
    ((hker.baseChange L).quotient_kernelHopfIdeal
      (G := FiniteTypeCommHopfAlgCat.baseChange (K := L) K)
      (N := FiniteTypeCommHopfAlgCat.baseChange (K := L)
        (FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f.hom))) h)

end HopfIdeal

end TauCeti
