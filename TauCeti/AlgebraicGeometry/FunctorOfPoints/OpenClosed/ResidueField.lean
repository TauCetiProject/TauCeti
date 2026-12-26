/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.Algebra.Category.CommAlgCat.Quotient

/-!
# Open subfunctors are detected on residue fields

Let `G` be an open subfunctor of a presheaf `F` on the algebraic affine site `(CommAlgCat R)ᵒᵖ`.
At a point with values in a field the ideal cutting out `G` is `⊥` or `⊤`, so membership in `G`
is unchanged by restriction along maps of fields. A point `x ∈ F(A)` lies in `G` iff its
restrictions to all residue fields `κ(p)` of `A` do, since an ideal of `A` is the unit ideal iff it
lies in no prime.

## Main declarations

* `TauCeti.FunctorOfPoints.primeResidueField`, `TauCeti.FunctorOfPoints.toPrimeResidueField`: the
  residue field `κ(p)` of a prime `p` of an `R`-algebra `A`, with the map `A ⟶ κ(p)`.
* `TauCeti.FunctorOfPoints.mem_iff_eq_top_of_forall_map_mem_iff`: a point lies in an open
  subfunctor iff the ideal cutting it out there is the unit ideal.
* `TauCeti.FunctorOfPoints.IsOpenSubfunctor.map_mem_iff_of_field`: membership of a point with
  values in a field is unchanged by restriction along a map to a nonzero ring.
* `TauCeti.FunctorOfPoints.IsOpenSubfunctor.mem_of_map_mem_of_isNilpotent`: along a surjection
  with nilpotent kernel, membership of a point follows from membership of its image.
* `TauCeti.FunctorOfPoints.mem_iff_forall_map_toPrimeResidueField_mem`: membership in an open
  subfunctor is detected on residue fields.
* `TauCeti.FunctorOfPoints.isOpenSubfunctor_of_forall_isField`,
  `TauCeti.FunctorOfPoints.mem_iff_not_le_ker_of_isField`: openness and membership read off from
  maps to fields.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {G : Subfunctor F}

/-- The residue field `κ(p)` of a prime `p` of an `R`-algebra `A`, as an `R`-algebra. -/
noncomputable abbrev primeResidueField {A : CommAlgCat.{u} R} (p : PrimeSpectrum A) :
    CommAlgCat.{u} R :=
  CommAlgCat.of R p.asIdeal.ResidueField

/-- The quotient map `A ⟶ κ(p)` to the residue field of a prime `p` of `A`. -/
noncomputable abbrev toPrimeResidueField {A : CommAlgCat.{u} R} (p : PrimeSpectrum A) :
    A ⟶ primeResidueField p :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom R A p.asIdeal.ResidueField)

/-- Along the residue field `κ(p)`, the condition `I.map φ = ⊤` cutting out an open subfunctor
says that `I` is not contained in `p`. -/
theorem map_toPrimeResidueField_eq_top_iff {A : CommAlgCat.{u} R} (I : Ideal A)
    (p : PrimeSpectrum A) :
    I.map ((toPrimeResidueField p).hom : A →+* p.asIdeal.ResidueField) = ⊤ ↔ ¬ I ≤ p.asIdeal :=
  Ideal.map_algebraMap_residueField_eq_top_iff I p.asIdeal

/-- If an ideal `I` cuts out `G` at a point `x`, then `x` lies in `G` iff `I` is the unit ideal. -/
theorem mem_iff_eq_top_of_forall_map_mem_iff {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}
    {I : Ideal A} (hI : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      F.map φ.op.op x ∈ G.obj (op (op B)) ↔ I.map (φ.hom : A →+* B) = ⊤) :
    x ∈ G.obj _ ↔ I = ⊤ := by
  simpa using hI _ (𝟙 _)

/-- **Membership of field-valued points is invariant under field maps.** For an open subfunctor
`G`, a point `y` with values in a field `K` lies in `G` iff its restriction along a map `K ⟶ L` to
a nonzero ring does. -/
theorem IsOpenSubfunctor.map_mem_iff_of_field (hG : IsOpenSubfunctor G) {K L : CommAlgCat.{u} R}
    (hK : IsField K) [Nontrivial L] (y : F.obj (op (op K))) (φ : K ⟶ L) :
    F.map φ.op.op y ∈ G.obj _ ↔ y ∈ G.obj _ := by
  let := hK.toField
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG K y
  rw [hI, mem_iff_eq_top_of_forall_map_mem_iff hI]
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · simp
  · exact iff_of_true (Ideal.map_top _) rfl

/-- **Membership lifts along nilpotent thickenings.** Along a surjection `π : B ⟶ A` with
nilpotent kernel, a point `x ∈ F(B)` lies in an open subfunctor `G` once its image in `F(A)` does:
an ideal of `B` whose image is the unit ideal contains some `b` with `π b = 1`, and
`b = 1 - (1 - b)` is a unit. Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/Lib/General/Geometry/EtaleCharts.lean` (`New.Variety.IsOpenSubfunctor.mem_of_isSquareZero`,
for square-zero kernels). -/
theorem IsOpenSubfunctor.mem_of_map_mem_of_isNilpotent (hG : IsOpenSubfunctor G)
    {A B : CommAlgCat.{u} R} (π : B ⟶ A) (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker (π.hom : B →+* A))) {x : F.obj (op (op B))}
    (hx : F.map π.op.op x ∈ G.obj (op (op A))) : x ∈ G.obj (op (op B)) := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG B x
  rw [mem_iff_eq_top_of_forall_map_mem_iff hI]
  have h1 : (1 : A) ∈ I.map (π.hom : B →+* A) := ((hI A π).1 hx).symm ▸ Submodule.mem_top
  obtain ⟨b, hb, hb1⟩ := (Ideal.mem_map_iff_of_surjective _ hπ).1 h1
  obtain ⟨n, hn⟩ := hker
  have hker : 1 - b ∈ RingHom.ker (π.hom : B →+* A) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    exact sub_eq_zero.2 hb1.symm
  have h1b : IsNilpotent (1 - b) := ⟨n, by simpa [hn] using Ideal.pow_mem_pow hker n⟩
  exact Ideal.eq_top_of_isUnit_mem _ hb (by simpa using h1b.isUnit_one_sub)

/-- **Points of an open subfunctor are detected on residue fields.** A point `x ∈ F(A)` lies in an
open subfunctor `G` iff its restrictions to all residue fields `κ(p)` of `A` do. -/
theorem mem_iff_forall_map_toPrimeResidueField_mem (hG : IsOpenSubfunctor G)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    x ∈ G.obj _ ↔ ∀ p : PrimeSpectrum A, F.map (toPrimeResidueField p).op.op x ∈ G.obj _ := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  simp only [hI, mem_iff_eq_top_of_forall_map_mem_iff hI]
  refine ⟨fun h p ↦ (map_toPrimeResidueField_eq_top_iff I p).2 fun hp ↦
    p.isPrime.ne_top (top_le_iff.1 (h ▸ hp)), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  exact (map_toPrimeResidueField_eq_top_iff I ⟨m, hm.isPrime⟩).1 (h ⟨m, hm.isPrime⟩) hIm

/-- A subfunctor `H` of `F` is open if for every point `x ∈ F(A)` there is an ideal `I` of `A` such
that, for every map `φ : A ⟶ B` of algebras, `F(φ)(x)` lies in `H(B)` exactly when no map from `B`
to a field kills the image of `I`. -/
theorem isOpenSubfunctor_of_forall_isField {H : Subfunctor F}
    (hH : ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), ∃ I : Ideal A,
      ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B), F.map φ.op.op x ∈ H.obj (op (op B)) ↔
        ∀ (K : CommAlgCat.{u} R) (ψ : B ⟶ K), IsField K →
          ¬ I ≤ RingHom.ker ((φ ≫ ψ).hom : A →+* K)) :
    IsOpenSubfunctor H :=
  (isOpenSubfunctor_iff _).2 fun A x ↦ (hH A x).imp fun I hI B φ ↦
    (hI B φ).trans (Ideal.map_eq_top_iff_forall_isField_not_le_ker I φ).symm

/-- Over a field, a point lies in an open subfunctor exactly when the map to the field does not kill
the ideal of the subfunctor at the point. -/
theorem mem_iff_not_le_ker_of_isField {A : CommAlgCat.{u} R} {x : F.obj (op (op A))} {I : Ideal A}
    (hI : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      F.map φ.op.op x ∈ G.obj (op (op B)) ↔ I.map (φ.hom : A →+* B) = ⊤)
    {K : CommAlgCat.{u} R} (hK : IsField K) (χ : A ⟶ K) :
    F.map χ.op.op x ∈ G.obj (op (op K)) ↔ ¬ I ≤ RingHom.ker (χ.hom : A →+* K) := by
  let := hK.toField
  rw [hI, ← Ideal.map_eq_bot_iff_le_ker]
  exact ⟨fun h ↦ h ▸ top_ne_bot, (Ideal.eq_bot_or_top _).resolve_left⟩

end TauCeti.FunctorOfPoints
