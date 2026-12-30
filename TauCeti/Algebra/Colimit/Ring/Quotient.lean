/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotients of direct limits of commutative rings

For a family of ideals preserved by the transition maps, the quotient by the supremum of
their images is the direct limit of the stage quotients.

## Main results

* `TauCeti.Ring.DirectLimit.quotientEquiv` gives the comparison for one system.
* `TauCeti.Ring.DirectLimit.quotientCongr` transports compatible equivalences of stage
  quotients to the quotients of the limits. The representative formula determines it uniquely.
* `TauCeti.Ring.DirectLimit.iSup_map_span_pow` identifies the ideal for a compatible parameter
  power in a directed system. Exponents one and p give the two reductions in the tower
  comparison of PerfectoidSpaces P7.13 before completion.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.2(i), p. 19,
  for the subsequent tilt comparison.
* Mathlib, `Ring.DirectLimit.lift`, `Ring.DirectLimit.congr` and `Ideal.Quotient.lift`.

AI assistance: OpenAI Codex.
-/

public section

namespace TauCeti.Ring.DirectLimit

open _root_.Ring.DirectLimit Ideal

universe u v w

variable {ι : Type u} [Preorder ι] {G : ι → Type v} [∀ i, CommRing (G i)]
  {H : ι → Type w} [∀ i, CommRing (H i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} {g : ∀ i j, i ≤ j → H i →+* H j}
  {I : ∀ i, Ideal (G i)} {J : ∀ i, Ideal (H i)}

variable (hI : ∀ i j (h : i ≤ j), I i ≤ (I j).comap (f i j h))

/-- The map to the limit of quotients before factoring through the quotient. -/
private noncomputable def toLimit :
    _root_.Ring.DirectLimit G (f · · ·) →+*
      _root_.Ring.DirectLimit (fun i ↦ G i ⧸ I i)
        (fun i j h ↦ quotientMap (I j) (f i j h) (hI i j h)) :=
  lift G (f · · ·) _ (fun i ↦
    (of (fun j ↦ G j ⧸ I j) (fun j k h ↦ quotientMap _ (f j k h) (hI j k h)) i).comp
      (Ideal.Quotient.mk (I i))) fun i j h x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← quotientMap_mk (H := hI i j h), of_f]

/-- The map induced by the stage maps into the quotient of the limit. -/
private noncomputable def toQuotient :
    _root_.Ring.DirectLimit (fun i ↦ G i ⧸ I i)
      (fun i j h ↦ quotientMap (I j) (f i j h) (hI i j h)) →+*
      (_root_.Ring.DirectLimit G (f · · ·) ⧸ ⨆ i, (I i).map (of G (f · · ·) i)) :=
  lift _ _ _ (fun i ↦ quotientMap _ (of G (f · · ·) i)
    (map_le_iff_le_comap.mp (le_iSup (fun j ↦ (I j).map (of G (f · · ·) j)) i)))
    fun i j h x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [quotientMap_mk, quotientMap_mk, quotientMap_mk, of_f]

/-- The quotient of the direct limit by the supremum of the stage ideal images is
equivalent to the direct limit of the stage quotients. -/
noncomputable def quotientEquiv :
    (_root_.Ring.DirectLimit G (f · · ·) ⧸ ⨆ i, (I i).map (of G (f · · ·) i)) ≃+*
      _root_.Ring.DirectLimit (fun i ↦ G i ⧸ I i)
        (fun i j h ↦ quotientMap (I j) (f i j h) (hI i j h)) := by
  have hker : (⨆ i, (I i).map (of G (f · · ·) i)) ≤ RingHom.ker (toLimit hI) := by
    refine iSup_le fun i ↦ map_le_iff_le_comap.mpr fun x hx ↦ ?_
    rw [mem_comap, RingHom.mem_ker, toLimit, lift_of, RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  refine RingEquiv.ofRingHom
    (Ideal.Quotient.lift _ (toLimit hI) (fun _ hx ↦ RingHom.mem_ker.mp (hker hx)))
    (toQuotient hI) ?_ ?_
  · apply _root_.Ring.DirectLimit.hom_ext
    intro i
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    simp only [toQuotient, lift_of, quotientMap_mk, Ideal.Quotient.lift_mk, toLimit,
      RingHom.comp_apply]
  · apply Ideal.Quotient.ringHom_ext
    apply _root_.Ring.DirectLimit.hom_ext
    intro i
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    simp only [Ideal.Quotient.lift_mk, toLimit, lift_of, toQuotient, quotientMap_mk,
      RingHom.comp_apply]

/-- A stage representative maps to the image of its class in the stage quotient. -/
@[simp]
theorem quotientEquiv_apply_mk_of (i : ι) (x : G i) :
    quotientEquiv hI (Ideal.Quotient.mk _ (of G (f · · ·) i x)) =
      of (fun j ↦ G j ⧸ I j) (fun j k h ↦ quotientMap _ (f j k h) (hI j k h)) i
        (Ideal.Quotient.mk (I i) x) := by
  rw [quotientEquiv, RingEquiv.ofRingHom_apply, Ideal.Quotient.lift_mk]
  rw [toLimit, lift_of, RingHom.comp_apply]

/-- The inverse sends a stage class to the class of its image in the direct limit. -/
@[simp]
theorem quotientEquiv_symm_apply_of_mk (i : ι) (x : G i) :
    (quotientEquiv hI).symm
      (of (fun j ↦ G j ⧸ I j) (fun j k h ↦ quotientMap _ (f j k h) (hI j k h)) i
        (Ideal.Quotient.mk (I i) x)) =
      Ideal.Quotient.mk _ (of G (f · · ·) i x) :=
  (quotientEquiv hI).symm_apply_eq.mpr (quotientEquiv_apply_mk_of hI i x).symm

variable (hJ : ∀ i j (h : i ≤ j), J i ≤ (J j).comap (g i j h))
  (β : ∀ i, (G i ⧸ I i) ≃+* (H i ⧸ J i))
  (hβ : ∀ i j (h : i ≤ j), (β j).toRingHom.comp (quotientMap _ (f i j h) (hI i j h)) =
    (quotientMap _ (g i j h) (hJ i j h)).comp (β i).toRingHom)

/-- Compatible equivalences of stage quotients induce an equivalence of the quotients
of the direct limits. -/
noncomputable def quotientCongr :
    (_root_.Ring.DirectLimit G (f · · ·) ⧸ ⨆ i, (I i).map (of G (f · · ·) i)) ≃+*
    (_root_.Ring.DirectLimit H (g · · ·) ⧸ ⨆ i, (J i).map (of H (g · · ·) i)) :=
  ((quotientEquiv hI).trans (congr β hβ)).trans (quotientEquiv hJ).symm

/-- The induced equivalence respects the given equivalence on each pair of representatives. -/
theorem quotientCongr_apply_mk_of (i : ι) (x : G i) (y : H i)
    (h : β i (Ideal.Quotient.mk (I i) x) = Ideal.Quotient.mk (J i) y) :
    quotientCongr hI hJ β hβ (Ideal.Quotient.mk _ (of G (f · · ·) i x)) =
      Ideal.Quotient.mk _ (of H (g · · ·) i y) := by
  rw [quotientCongr, RingEquiv.trans_apply, RingEquiv.trans_apply, quotientEquiv_apply_mk_of]
  rw [congr_apply_of (f := fun j k h ↦ quotientMap _ (f j k h) (hI j k h))
    (f' := fun j k h ↦ quotientMap _ (g j k h) (hJ j k h)) β hβ (Ideal.Quotient.mk (I i) x),
    h, quotientEquiv_symm_apply_of_mk]

/-- The inverse sends the class of the second representative back to that of the first. -/
theorem quotientCongr_symm_apply_mk_of (i : ι) (x : G i) (y : H i)
    (h : β i (Ideal.Quotient.mk (I i) x) = Ideal.Quotient.mk (J i) y) :
    (quotientCongr hI hJ β hβ).symm (Ideal.Quotient.mk _ (of H (g · · ·) i y)) =
      Ideal.Quotient.mk _ (of G (f · · ·) i x) :=
  (quotientCongr hI hJ β hβ).symm_apply_eq.mpr
    (quotientCongr_apply_mk_of hI hJ β hβ i x y h).symm

/-- The representative formula determines the comparison even among ring homomorphisms. -/
theorem quotientCongr_unique
    (c : (_root_.Ring.DirectLimit G (f · · ·) ⧸ ⨆ i, (I i).map (of G (f · · ·) i)) →+*
      (_root_.Ring.DirectLimit H (g · · ·) ⧸ ⨆ i, (J i).map (of H (g · · ·) i)))
    (hc : ∀ i (x : G i) (y : H i), β i (Ideal.Quotient.mk (I i) x) = Ideal.Quotient.mk (J i) y →
      c (Ideal.Quotient.mk _ (of G (f · · ·) i x)) = Ideal.Quotient.mk _ (of H (g · · ·) i y)) :
    c = (quotientCongr hI hJ β hβ).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply _root_.Ring.DirectLimit.hom_ext
  intro i
  apply RingHom.ext
  intro x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (β i (Ideal.Quotient.mk (I i) x))
  exact (hc i x y hy.symm).trans (quotientCongr_apply_mk_of hI hJ β hβ i x y hy.symm).symm

/-- In a directed system the images of a compatible parameter agree, so the supremum
of the images of the principal ideals of its powers is generated by a single power. -/
theorem iSup_map_span_pow [IsDirectedOrder ι] (a : ∀ i, G i)
    (ha : ∀ i j (h : i ≤ j), f i j h (a i) = a j) (k : ι) (n : ℕ) :
    (⨆ i, (span {a i ^ n}).map (of G (f · · ·) i)) =
      span {of G (f · · ·) k (a k) ^ n} := by
  have he (i : ι) : of G (f · · ·) i (a i) = of G (f · · ·) k (a k) := by
    obtain ⟨j, hij, hkj⟩ := exists_ge_ge i k
    rw [← of_f hij, ← of_f hkj, ha, ha]
  have hspan (i : ι) : (span {a i ^ n}).map (of G (f · · ·) i) =
      span {of G (f · · ·) k (a k) ^ n} := by
    rw [map_span, Set.image_singleton, map_pow, he]
  have : Nonempty ι := ⟨k⟩
  simp_rw [hspan, iSup_const]

end TauCeti.Ring.DirectLimit
