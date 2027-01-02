/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
public import TauCeti.KnotTheory.Khovanov.Resolution.Support
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic

/-!
# The normalized Khovanov complex

For a planar oriented PD-code, `TauCeti.OrientedPDCode.khovanovComplex` is a quantum-indexed
family of native cochain complexes. A state with B-resolutions `S` occurs in cochain degree
`|S| - n₋` and carries the quantum shift `|S| + n₊ - 2n₋`. The differential retains the cube
sign `(-1)^(#{b ∈ S | b < a})` on the saddle adding `a`.

`khovanovComplexXIso` identifies its terms with the finite biproduct of these quantum pieces.
The inclusions and projections characterize the terms, and `ι_khovanovComplex_d` gives the
signed saddle differential. The complex is supported in `[-n₋, n₊]` in cochain degree and in
quantum degrees congruent to `D.componentCount` modulo two.

`khovanovComplexShiftIso` compares this explicit state convention to the native cochain shift
of the bracket. Its degree-`i` component is `(-1)^(i * n₋)`, since native shifts change the
differential by `(-1)^n₋`. Quantum shifts raise degrees: the component at `j` uses the bracket
at `j - (n₊ - 2n₋)`. Through this comparison, `khovanovComplexHomotopyEquivOfBracket` carries
homotopy equivalences of brackets to normalized complexes.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), §3.
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §2.2.
-/

public section

noncomputable section

open CategoryTheory Limits Finset HomologicalComplex

namespace TauCeti.OrientedPDCode

universe u

variable {n : ℕ} (D : OrientedPDCode n)

variable (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]

/-- The normalized Khovanov complex of a planar oriented diagram. Quantum degree `j` uses
bracket degree `j - n₊ + 2n₋`, and cochain degree `i` uses cube height `i + n₋`.
Restriction translates indices while preserving the original signed saddle differential. -/
def khovanovComplex : GradedObject ℤ (CochainComplex (ModuleCat.{u} R) ℤ) :=
  fun j ↦ ((ComplexShape.embeddingUpAdd (D.negativeCrossingCount : ℤ)).restrictionFunctor
    (ModuleCat.{u} R)).obj ((D.toPDCode.resolutionCube hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex)

/-- The definition of the normalized complex as an index translation of the bracket. -/
theorem khovanovComplex_apply (j : ℤ) :
    D.khovanovComplex hD R j =
      ((ComplexShape.embeddingUpAdd (D.negativeCrossingCount : ℤ)).restrictionFunctor
        (ModuleCat.{u} R)).obj ((D.toPDCode.resolutionCube hD R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex) := (rfl)

variable (j : ℤ)

/-- The normalized term in degree `i` is the signed cube term of height `i + n₋`. -/
theorem khovanovComplex_X (i : ℤ) :
    (D.khovanovComplex hD R j).X i =
      (D.toPDCode.resolutionCube hD R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex.X
          (i + D.negativeCrossingCount) := by
  simp [khovanovComplex]

/-- Normalization translates the differential without changing its cube signs. -/
theorem khovanovComplex_d (i l : ℤ) :
    (D.khovanovComplex hD R j).d i l =
      eqToHom (D.khovanovComplex_X hD R j i) ≫
        (D.toPDCode.resolutionCube hD R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex.d
            (i + D.negativeCrossingCount) (l + D.negativeCrossingCount) ≫
              eqToHom (D.khovanovComplex_X hD R j l).symm :=
  restriction_d_eq _ (ComplexShape.embeddingUpAdd (D.negativeCrossingCount : ℤ))
    (ComplexShape.embeddingUpAdd_f _ i) (ComplexShape.embeddingUpAdd_f _ l)

/-- Comparison with the native cochain shift of the quantum-shifted bracket. The comparison
multiplies cochain degree `i` by `(-1)^(i * n₋)`. -/
def khovanovComplexShiftIso :
    D.khovanovComplex hD R j ≅
      (D.toPDCode.khovanovBracket hD R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount))⟦
          (D.negativeCrossingCount : ℤ)⟧ :=
  (CochainComplex.restrictionAddIsoShift (ModuleCat.{u} R)
    D.negativeCrossingCount).app _ ≪≫
      (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ)
        (D.negativeCrossingCount : ℤ)).mapIso
          (eqToIso (D.toPDCode.khovanovBracket_apply hD R _).symm)

/-- The forward shift comparison carries the degreewise normalization sign. -/
@[simp]
theorem khovanovComplexShiftIso_hom_f (i : ℤ) :
    (D.khovanovComplexShiftIso hD R j).hom.f i =
      (i * D.negativeCrossingCount).negOnePow •
        eqToHom (by
          rw [CochainComplex.shiftFunctor_obj_X', PDCode.khovanovBracket_apply,
            khovanovComplex_X]) := by
  simp only [khovanovComplexShiftIso, khovanovComplex, Iso.trans_hom, HomologicalComplex.comp_f,
    Iso.app_hom, CochainComplex.restrictionAddIsoShift_hom_app_f, Functor.mapIso_hom, eqToIso.hom,
    CochainComplex.shiftFunctor_map_f', HomologicalComplex.eqToHom_f, restrictionXIso,
    Linear.units_smul_comp, eqToHom_trans]
  rfl

/-- The inverse shift comparison carries the same degreewise sign. -/
@[simp]
theorem khovanovComplexShiftIso_inv_f (i : ℤ) :
    (D.khovanovComplexShiftIso hD R j).inv.f i =
      (i * D.negativeCrossingCount).negOnePow •
        eqToHom (by
          rw [CochainComplex.shiftFunctor_obj_X', PDCode.khovanovBracket_apply,
            khovanovComplex_X]) := by
  rw [← cancel_mono ((D.khovanovComplexShiftIso hD R j).hom.f i)]
  calc
    _ = 𝟙 _ := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun f ↦ f.f i) (D.khovanovComplexShiftIso hD R j).inv_hom_id
    _ = _ := by
      rw [khovanovComplexShiftIso_hom_f]
      simp [Units.smul_def, smul_smul, ← Units.val_mul]

/-- A homotopy equivalence of brackets `⟦C⟧ᵏ' ≃ ⟦D⟧ᵏ⟦s⟧` gives one of normalized Khovanov complexes
in quantum degree `j`, when `k'` and `k` are the bracket degrees which the normalizations assign to
`j` and the shift `s` accounts for the change of the number of negative crossings. -/
def khovanovComplexHomotopyEquivOfBracket {m : ℕ} (C : OrientedPDCode m)
    (hC : C.toPDCode.IsPlanar) {j k k' s : ℤ}
    (hk' : k' = j - C.positiveCrossingCount + 2 * C.negativeCrossingCount)
    (hk : k = j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)
    (hs : s + C.negativeCrossingCount = D.negativeCrossingCount)
    (e : HomotopyEquiv (C.toPDCode.khovanovBracket hC R k')
      ((D.toPDCode.khovanovBracket hD R k)⟦s⟧)) :
    HomotopyEquiv (C.khovanovComplex hC R j) (D.khovanovComplex hD R j) :=
  (HomotopyEquiv.ofIso (C.khovanovComplexShiftIso hC R j ≪≫
      eqToIso (congrArg (fun l ↦ (C.toPDCode.khovanovBracket hC R l)⟦_⟧) hk'.symm))).trans <|
    (e.shift (C.negativeCrossingCount : ℤ)).trans <| HomotopyEquiv.ofIso <|
      ((shiftFunctorAdd' (CochainComplex (ModuleCat.{u} R) ℤ) s (C.negativeCrossingCount : ℤ)
        (D.negativeCrossingCount : ℤ) hs).app _).symm ≪≫
          eqToIso (by rw [hk]) ≪≫ (D.khovanovComplexShiftIso hD R j).symm

/-- The normalized cube vertex is precisely the quantum piece shifted by the state's
`stateQuantumShift`. -/
theorem resolutionCube_obj_normalized (S : Finset (Fin n)) :
    (D.toPDCode.resolutionCube hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).obj S =
        ModuleCat.of R ((Khovanov.circleQuantumGrading R
          (D.toPDCode.ResolvedCircle (PDCode.cubeState S))).piece
            (j - D.stateQuantumShift (PDCode.cubeState S))) := by
  rw [PDCode.resolutionCube_obj, stateQuantumShift_cubeState]
  have hq : j - D.positiveCrossingCount + 2 * D.negativeCrossingCount - (#S : ℤ) =
      j - ((#S : ℤ) + D.positiveCrossingCount - 2 * D.negativeCrossingCount) := by omega
  rw [hq]

/-- The inclusion of a state vertex into the normalized cochain term of height `i + n₋`. -/
def khovanovComplexι {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    (D.toPDCode.resolutionCube hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).obj S.val ⟶
        (D.khovanovComplex hD R j).X i :=
  (D.toPDCode.resolutionCube hD R
    (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplexι S ≫
      eqToHom (D.khovanovComplex_X hD R j i).symm

/-- The inclusion of a state vertex is its inclusion into the signed cube term of height
`i + n₋`, which is the normalized term in degree `i`. -/
theorem khovanovComplexι_def {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R j S =
      (D.toPDCode.resolutionCube hD R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplexι S ≫
          eqToHom (D.khovanovComplex_X hD R j i).symm := (rfl)

/-- The projection of a normalized cochain term onto a state vertex. -/
def khovanovComplexπ {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    (D.khovanovComplex hD R j).X i ⟶
      (D.toPDCode.resolutionCube hD R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).obj S.val :=
  eqToHom (D.khovanovComplex_X hD R j i) ≫
    (D.toPDCode.resolutionCube hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplexπ S

/-- The normalized state projection is the cube projection after the index translation. -/
theorem khovanovComplexπ_def {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexπ hD R j S =
      eqToHom (D.khovanovComplex_X hD R j i) ≫
        (D.toPDCode.resolutionCube hD R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplexπ S := (rfl)

/-- The state projections followed by their inclusions sum to the identity of a normalized
cochain term. -/
@[simp]
theorem khovanovComplex_total (i : ℤ) :
    ∑ S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount},
      D.khovanovComplexπ hD R j S ≫ D.khovanovComplexι hD R j S = 𝟙 _ := by
  have h := congrArg (fun f ↦ eqToHom (D.khovanovComplex_X hD R j i) ≫ f ≫
    eqToHom (D.khovanovComplex_X hD R j i).symm)
    ((D.toPDCode.resolutionCube hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex_total
        (i + D.negativeCrossingCount))
  simpa only [khovanovComplexπ_def, khovanovComplexι_def, Preadditive.comp_sum,
    Preadditive.sum_comp, Category.assoc, Category.id_comp, eqToHom_trans,
    eqToHom_refl] using h

/-- Inclusion followed by projection is the identity on a state summand. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_π_self {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R j S ≫ D.khovanovComplexπ hD R j S = 𝟙 _ := by
  simp [khovanovComplexι, khovanovComplexπ]

/-- Inclusion followed by projection onto a distinct state vanishes. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_π_of_ne {i : ℤ}
    {S T : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}} (h : S ≠ T) :
    D.khovanovComplexι hD R j S ≫ D.khovanovComplexπ hD R j T = 0 := by
  simp [khovanovComplexι, khovanovComplexπ, Functor.cubeComplexι_π_of_ne _ h]

/-- Morphisms out of a normalized term are determined by their state restrictions. -/
@[ext]
theorem khovanovComplex_hom_ext {i : ℤ} {A : ModuleCat.{u} R}
    {f g : (D.khovanovComplex hD R j).X i ⟶ A}
    (h : ∀ S, D.khovanovComplexι hD R j S ≫ f = D.khovanovComplexι hD R j S ≫ g) : f = g := by
  rw [← cancel_epi (eqToHom (D.khovanovComplex_X hD R j i).symm)]
  apply Functor.cubeComplex_hom_ext
  simpa only [Category.assoc, khovanovComplexι] using h

/-- Morphisms into a normalized term are determined by their state projections. -/
@[ext 1001]
theorem khovanovComplex_hom_ext' {i : ℤ} {A : ModuleCat.{u} R}
    {f g : A ⟶ (D.khovanovComplex hD R j).X i}
    (h : ∀ S, f ≫ D.khovanovComplexπ hD R j S = g ≫ D.khovanovComplexπ hD R j S) : f = g := by
  rw [← cancel_mono (eqToHom (D.khovanovComplex_X hD R j i))]
  apply Functor.cubeComplex_hom_ext'
  simpa only [Category.assoc, khovanovComplexπ] using h

/-- Each normalized term is the finite biproduct of the quantum pieces of its states.
The index equation `|S| = i + n₋` is equivalent to `stateCochainDegree(S) = i`. -/
def khovanovComplexXIso (i : ℤ) :
    (D.khovanovComplex hD R j).X i ≅
      ⨁ fun S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount} ↦
        ModuleCat.of R ((Khovanov.circleQuantumGrading R
          (D.toPDCode.ResolvedCircle (PDCode.cubeState S.val))).piece
            (j - D.stateQuantumShift (PDCode.cubeState S.val))) :=
  eqToIso ((D.khovanovComplex_X hD R j i).trans
    ((D.toPDCode.resolutionCube hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex_X _)) ≪≫
    biproduct.mapIso (fun S : {S : Finset (Fin n) //
      (#S : ℤ) = i + D.negativeCrossingCount} ↦
        eqToIso (D.resolutionCube_obj_normalized hD R j S.val))

/-- On a state summand, the term comparison is the quantum-piece identification. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_comp_khovanovComplexXIso_hom {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R j S ≫ (D.khovanovComplexXIso hD R j i).hom =
      eqToHom (D.resolutionCube_obj_normalized hD R j S.val) ≫
        biproduct.ι (fun T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount} ↦
          ModuleCat.of R ((Khovanov.circleQuantumGrading R
            (D.toPDCode.ResolvedCircle (PDCode.cubeState T.val))).piece
              (j - D.stateQuantumShift (PDCode.cubeState T.val)))) S := by
  dsimp only [khovanovComplexXIso, Iso.trans]
  simp [khovanovComplexι, Category.assoc]

/-- The inverse term comparison includes a quantum piece as its state summand. -/
@[reassoc (attr := simp)]
theorem ι_comp_khovanovComplexXIso_inv {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    biproduct.ι (fun T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount} ↦
      ModuleCat.of R ((Khovanov.circleQuantumGrading R
        (D.toPDCode.ResolvedCircle (PDCode.cubeState T.val))).piece
          (j - D.stateQuantumShift (PDCode.cubeState T.val)))) S ≫
            (D.khovanovComplexXIso hD R j i).inv =
      eqToHom (D.resolutionCube_obj_normalized hD R j S.val).symm ≫
        D.khovanovComplexι hD R j S := by
  rw [← cancel_mono (D.khovanovComplexXIso hD R j i).hom]
  simp

/-- Projecting the term comparison onto a quantum piece gives the state projection. -/
@[reassoc (attr := simp)]
theorem khovanovComplexXIso_hom_comp_π {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    (D.khovanovComplexXIso hD R j i).hom ≫
      biproduct.π (fun T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount} ↦
        ModuleCat.of R ((Khovanov.circleQuantumGrading R
          (D.toPDCode.ResolvedCircle (PDCode.cubeState T.val))).piece
            (j - D.stateQuantumShift (PDCode.cubeState T.val)))) S =
      D.khovanovComplexπ hD R j S ≫
        eqToHom (D.resolutionCube_obj_normalized hD R j S.val) := by
  dsimp only [khovanovComplexXIso, Iso.trans]
  rw [eqToIso.hom, ← eqToHom_trans (D.khovanovComplex_X hD R j i)
    ((D.toPDCode.resolutionCube hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex_X _)]
  simp only [khovanovComplexπ, Category.assoc, biproduct.mapIso_hom, biproduct.map_π,
    eqToIso.hom, Functor.eqToHom_comp_cubeComplexπ_assoc]

/-- The product coordinates of the term comparison are its normalized state projections. -/
@[simp]
theorem khovanovComplexXIso_biproductIsoPi_apply (i : ℤ)
    (x : (D.khovanovComplex hD R j).X i)
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    ((ModuleCat.biproductIsoPi _).hom ((D.khovanovComplexXIso hD R j i).hom x)) S =
      (eqToHom (D.resolutionCube_obj_normalized hD R j S.val)).hom
        ((D.khovanovComplexπ hD R j S).hom x) := by
  have h := congrArg (fun f ↦ (D.khovanovComplexXIso hD R j i).hom ≫
    (ModuleCat.biproductIsoPi _).hom ≫ f)
    (ModuleCat.biproductIsoPi_inv_comp_π _ S)
  simp only [Iso.hom_inv_id_assoc, khovanovComplexXIso_hom_comp_π] at h
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearMap.proj_apply] using (congrArg (fun f ↦ f.hom x) h).symm

/-- The inverse term comparison projects a quantum piece onto its state vertex. -/
@[reassoc (attr := simp)]
theorem khovanovComplexXIso_inv_comp_π {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    (D.khovanovComplexXIso hD R j i).inv ≫ D.khovanovComplexπ hD R j S =
      biproduct.π (fun T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount} ↦
        ModuleCat.of R ((Khovanov.circleQuantumGrading R
          (D.toPDCode.ResolvedCircle (PDCode.cubeState T.val))).piece
            (j - D.stateQuantumShift (PDCode.cubeState T.val)))) S ≫
        eqToHom (D.resolutionCube_obj_normalized hD R j S.val).symm := by
  rw [← cancel_epi (D.khovanovComplexXIso hD R j i).hom]
  simp

/-- The normalized differential on a state is the sum of the saddle edges with the original
cube signs. Each cube edge is identified with its actual saddle by
`PDCode.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι`. -/
@[reassoc]
theorem ι_khovanovComplex_d {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R j S ≫ (D.khovanovComplex hD R j).d i (i + 1) =
      ∑ a : (S.valᶜ : Finset (Fin n)), ((-1 : ℤ) ^ #{b ∈ S.val | b < a.val}) •
        (D.toPDCode.resolutionCube hD R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).map
            (homOfLE (S.val.subset_insert a.val)) ≫
          D.khovanovComplexι hD R j ⟨insert a.val S.val, by
            rw [card_insert_of_notMem (mem_compl.1 a.property), Nat.cast_succ, S.property]
            omega⟩ := by
  have h := (D.toPDCode.resolutionCube hD R
    (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).ι_cubeComplex_d S
  let F := D.toPDCode.resolutionCube hD R
    (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)
  let e : (i + D.negativeCrossingCount : ℤ) + 1 = i + 1 + D.negativeCrossingCount := by omega
  have hh := congrArg (fun f ↦ f ≫ (F.cubeComplex.XIsoOfEq e).hom ≫
    eqToHom (D.khovanovComplex_X hD R j (i + 1)).symm) h
  simpa only [F, khovanovComplexι, khovanovComplex_d, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Preadditive.sum_comp, Preadditive.zsmul_comp,
    d_comp_XIsoOfEq_hom_assoc, Functor.cubeComplexι_comp_XIsoOfEq_hom_assoc] using hh

/-- No cochain terms occur below `-n₋`. -/
instance khovanovComplex_isStrictlyGE :
    (D.khovanovComplex hD R j).IsStrictlyGE (-(D.negativeCrossingCount : ℤ)) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  rw [khovanovComplex_X]
  exact (D.toPDCode.resolutionCube hD R
    (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).isZero_cubeComplex_X_of_neg
      (r := i + D.negativeCrossingCount) (by omega)

/-- No cochain terms occur above `n₊`. -/
instance khovanovComplex_isStrictlyLE :
    (D.khovanovComplex hD R j).IsStrictlyLE D.positiveCrossingCount := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have hn := D.positiveCrossingCount_add_negativeCrossingCount
  rw [khovanovComplex_X]
  exact (D.toPDCode.resolutionCube hD R
    (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).isZero_cubeComplex_X_of_card_lt
      (by simp only [Fintype.card_fin]; omega)

/-- The normalized chain groups vanish outside the cochain interval `[-n₋, n₊]`. -/
theorem isZero_khovanovComplex_X_of_cochain_notMem_Icc {i : ℤ}
    (hi : i ∉ Set.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount) (j : ℤ) :
    IsZero ((D.khovanovComplex hD R j).X i) :=
  (D.khovanovComplex hD R j).isZero_X_of_notMem_Icc
    (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount (by simpa using hi)

/-- The normalized chain groups vanish outside the translated extreme-resolution quantum
interval. Circle counts include all crossing-free components. -/
theorem isZero_khovanovComplex_X_of_quantum_notMem_Icc {j : ℤ}
    (hj : j ∉ Set.Icc
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount -
        D.toPDCode.stateLoopCount (PDCode.cubeState ∅))
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount + n +
        D.toPDCode.stateLoopCount (PDCode.cubeState Finset.univ))) (i : ℤ) :
    IsZero ((D.khovanovComplex hD R j).X i) := by
  rw [khovanovComplex_X, ← PDCode.khovanovBracket_apply]
  apply D.toPDCode.isZero_khovanovBracket_X_of_quantum_notMem_Icc hD R
  intro h
  rcases h with ⟨hl, hu⟩
  exact hj ⟨by omega, by omega⟩

/-- Every chain group of the normalized Khovanov complex vanishes in quantum degrees whose parity
differs from `D.componentCount`, over any commutative coefficient ring. -/
theorem isZero_khovanovComplex_X_of_mod_two_ne {j : ℤ}
    (hj : j % 2 ≠ (D.componentCount : ℤ) % 2) (i : ℤ) :
    IsZero ((D.khovanovComplex hD R j).X i) := by
  rw [khovanovComplex_X, Functor.isZero_cubeComplex_X_iff]
  intro S
  rw [D.resolutionCube_obj_normalized hD R j S.val, ModuleCat.isZero_of_iff_subsingleton,
    Submodule.subsingleton_iff_eq_bot]
  exact D.circleQuantumGrading_piece_eq_bot_of_mod_two_ne hD R (PDCode.cubeState S.val) hj

/-- The entire quantum-component Khovanov complex vanishes when `j % 2 ≠ D.componentCount % 2`. -/
theorem isZero_khovanovComplex_of_mod_two_ne {j : ℤ}
    (hj : j % 2 ≠ (D.componentCount : ℤ) % 2) :
    IsZero (D.khovanovComplex hD R j) := by
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  exact (D.isZero_khovanovComplex_X_of_mod_two_ne hD R hj i).eq_of_src _ _

/-- The normalized chain groups are supported in a finite rectangle in the two gradings
jointly. -/
theorem finite_bigradedSupport_khovanovComplex :
    {p : ℤ × ℤ | ¬ IsZero ((D.khovanovComplex hD R p.2).X p.1)}.Finite := by
  refine ((Set.finite_Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount).prod
    (Set.finite_Icc
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount -
        D.toPDCode.stateLoopCount (PDCode.cubeState ∅))
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount + n +
        D.toPDCode.stateLoopCount (PDCode.cubeState Finset.univ)))).subset ?_
  rintro ⟨i, j⟩ h
  constructor
  · by_contra hi
    exact h (D.isZero_khovanovComplex_X_of_cochain_notMem_Icc hD R hi j)
  · by_contra hj
    exact h (D.isZero_khovanovComplex_X_of_quantum_notMem_Icc hD R hj i)

end TauCeti.OrientedPDCode
