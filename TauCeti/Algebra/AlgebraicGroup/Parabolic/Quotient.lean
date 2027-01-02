/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange

/-!
# Parabolic subgroups of parabolic subgroups and of quotients

Let `G` be an affine group of finite type over a field.

* If `G → Q` is a quotient homomorphism with smooth kernel, then the inverse image in `G` of a
  parabolic subgroup of `Q` is a parabolic subgroup of `G`
  (`TauCeti.HopfIdeal.IsParabolic.map`).
* If `P` is a parabolic subgroup of `G`, then every parabolic subgroup of `P` is a parabolic
  subgroup of `G` (`TauCeti.HopfIdeal.IsParabolic.comapOfSurjective`).

The two statements together show the following for a parabolic subgroup `P` of `G` and a quotient
homomorphism `P → Q` with smooth kernel: the inverse image in `P` of a parabolic subgroup of `Q` is
a parabolic subgroup of `G` (`TauCeti.HopfIdeal.IsParabolic.comapOfSurjective_map`). This applies to
`Q = P/U` for the unipotent radical `U` of `P`.

Over an algebraically closed field a smooth subgroup is parabolic exactly when it contains a Borel
subgroup. The image in `Q` of a Borel subgroup `B` of `G` is smooth, connected and solvable, so a
conjugate of it lies in a given parabolic subgroup of `Q`. The conjugating point lifts to `G`, so a
conjugate of `B` lies in the inverse image. For the second statement, a Borel subgroup of `G`
contained in `P` is a Borel subgroup of `P`, and all Borel subgroups of `P` are conjugate in `P`.
The general case follows by base change to an algebraic closure.

## References

* J. S. Milne, *Algebraic Groups* (2017), §17.c.
* A. Borel, *Linear Algebraic Groups* (2nd ed., 1991), §§11.2, 11.14.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {Q G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **Inverse images of parabolic subgroups are parabolic**, for a quotient homomorphism `G → Q`
with smooth kernel over an algebraically closed field. See
`TauCeti.HopfIdeal.IsParabolic.map` for arbitrary fields. -/
theorem IsParabolicOverAlgClosed.map {J : HopfIdeal k Q} (hJ : IsParabolicOverAlgClosed k Q J)
    (p : Q.obj ⟶ G.obj) (hp : Function.Injective p.hom)
    (hN : smoothCommHopfAlgProperty k
      (CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.kernelHopfIdeal p))) :
    IsParabolicOverAlgClosed k G (J.map p.hom) := by
  have := hJ.isAlgClosed
  obtain ⟨C, hC, hJC⟩ := hJ.exists_le_isBorelOverAlgClosed
  obtain ⟨B, hB⟩ := exists_minimal_isBorelCandidate G
  -- The image in `Q` of the Borel subgroup `V(B)` of `G` has a conjugate in `V(C) ⊆ V(J)`.
  have hBp : IsBorelCandidate k Q (B.comap p.hom) := hB.prop.comap (ObjectProperty.homMk p)
  obtain ⟨q, hq⟩ := hC.exists_le_conjugate_of_isBorelCandidate hBp
  obtain ⟨g, rfl⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective k p hp q
  rw [← comap_conjugate] at hq
  have hB' := (isBorelOverAlgClosed_iff k G B).mpr ⟨this, hB⟩
  exact (hB'.conjugate g).isParabolicOverAlgClosed.of_le
    (map_le_iff.mpr fun _ hx ↦ mem_comap.mp (hq (hJC hx)))
    (.quotient_map p (p.faithfullyFlat_of_injective hp) hJ.smooth hN)

/-- **A parabolic subgroup of a parabolic subgroup is parabolic**, over an algebraically closed
field. See `TauCeti.HopfIdeal.IsParabolic.comapOfSurjective` for arbitrary fields. -/
theorem IsParabolicOverAlgClosed.comapOfSurjective (f : G.obj ⟶ Q.obj)
    (hf : Function.Surjective f.hom)
    (hI : IsParabolicOverAlgClosed k G (kerOfSurjective f.hom hf)) {J : HopfIdeal k Q}
    (hJ : IsParabolicOverAlgClosed k Q J) :
    IsParabolicOverAlgClosed k G (J.comapOfSurjective f.hom hf) := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_le_isBorelOverAlgClosed
  obtain ⟨C, hC, hJC⟩ := hJ.exists_le_isBorelOverAlgClosed
  let _ : RingHomSurjective (f.hom : G →+* Q) := ⟨hf⟩
  have hB' : (B.map f.hom).comapOfSurjective f.hom hf = B := by
    rw [comapOfSurjective_map, sup_eq_left.mpr hIB]
  -- The Borel subgroup `C` of `V(J)` is conjugate in `Q` to the Borel subgroup `B` of `G`.
  have hBQ : IsBorelOverAlgClosed k Q (B.map f.hom) :=
    .of_comapOfSurjective (ObjectProperty.homMk f) hf (hB'.symm ▸ hB)
  obtain ⟨g, hg⟩ := exists_conjugate_eq_comapOfSurjective _ _ f.hom hf (hBQ.exists_conjugate_eq hC)
  rw [hB'] at hg
  refine (hg ▸ hB.conjugate g).isParabolicOverAlgClosed.of_le (comapOfSurjective_mono _ hf hJC) ?_
  exact (smoothCommHopfAlgProperty k).prop_of_iso (f.quotientIsoOfSurjective hf J).symm hJ.smooth

/-- **Inverse images of parabolic subgroups are parabolic.** Let `p` be the coordinate map of a
quotient homomorphism `G → Q` with smooth kernel. If `J` cuts out a parabolic subgroup of `Q`, then
`J.map p` cuts out a parabolic subgroup of `G`. -/
theorem IsParabolic.map {J : HopfIdeal k Q} (hJ : J.IsParabolic k Q.obj)
    (p : Q.obj ⟶ G.obj) (hp : Function.Injective p.hom)
    (hN : smoothCommHopfAlgProperty k
      (CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.kernelHopfIdeal p))) :
    (J.map p.hom).IsParabolic k G.obj := by
  have h := (smoothCommHopfAlgProperty_quotient_baseChange_iff (K := AlgebraicClosure k) _).mpr hN
  rw [CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal] at h
  refine (isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj _).mpr ?_
  rw [CommHopfAlgCat.baseChangeHopfIdeal_map]
  exact ((isParabolic_iff_isParabolicOverAlgClosed_baseChange k Q.obj J).mp hJ).map _
    (CommHopfAlgCat.baseChangeMap_injective p hp) h

/-- **A parabolic subgroup of a parabolic subgroup is parabolic.** The coordinate map `f` identifies
`Q` with a parabolic subgroup of `G`, and `J.comapOfSurjective f` cuts out the image in `G` of the
subgroup `V(J)` of `Q`. -/
theorem IsParabolic.comapOfSurjective (f : G.obj ⟶ Q.obj) (hf : Function.Surjective f.hom)
    (hI : (kerOfSurjective f.hom hf).IsParabolic k G.obj) {J : HopfIdeal k Q}
    (hJ : J.IsParabolic k Q.obj) : (J.comapOfSurjective f.hom hf).IsParabolic k G.obj := by
  have hI' := (isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj _).mp hI
  refine (isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj _).mpr ?_
  rw [CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective]
  rw [← comapOfSurjective_bot, CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective,
    CommHopfAlgCat.baseChangeHopfIdeal_bot, comapOfSurjective_bot] at hI'
  exact hI'.comapOfSurjective _ _
    ((isParabolic_iff_isParabolicOverAlgClosed_baseChange k Q.obj J).mp hJ)

/-- **Inverse images in a parabolic subgroup are parabolic.** Let `P` be a parabolic subgroup of
`G`, and let `p` be the coordinate map of a quotient homomorphism `P → Q` with smooth kernel, for
instance a Levi quotient. The inverse image in `P` of a parabolic subgroup of `Q` is a parabolic
subgroup of `G`. -/
theorem IsParabolic.comapOfSurjective_map {I : HopfIdeal k G} (hI : I.IsParabolic k G.obj)
    {p : Q.obj ⟶ CommHopfAlgCat.quotient G.obj I} (hp : Function.Injective p.hom)
    (hN : smoothCommHopfAlgProperty k
      (CommHopfAlgCat.quotient _ (CommHopfAlgCat.kernelHopfIdeal p)))
    {J : HopfIdeal k Q} (hJ : J.IsParabolic k Q.obj) :
    ((J.map p.hom).comapOfSurjective (CommHopfAlgCat.mkQuotient G.obj I).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _)).IsParabolic k G.obj := by
  have hI' : (kerOfSurjective (CommHopfAlgCat.mkQuotient G.obj I).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _)).IsParabolic k G.obj := by
    simpa only [CommHopfAlgCat.hom_mkQuotient, kerOfSurjective_mkBialgHom] using hI
  exact IsParabolic.comapOfSurjective (Q := FiniteTypeCommHopfAlgCat.quotient G I) _ _ hI'
    (IsParabolic.map (G := FiniteTypeCommHopfAlgCat.quotient G I) hJ p hp hN)

end TauCeti.HopfIdeal
