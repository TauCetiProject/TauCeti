/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints.IntermediateField
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent

/-!
# Descent of Borel subgroups

Let `G` be an affine group of finite type over a commutative ring `k`, for instance a field or the
base of an integral model. This file studies Borel subgroups of the base changes `G_K` to fields `K`
over `k`, under `k`-algebra homomorphisms `f : K → L` of such fields. Here `K` and `L` may be the
same field and `f` an automorphism.

A closed subgroup of `G_K` is a Borel subgroup exactly when its base change along `f` is one. So a
Borel subgroup of `G_Ω` which is fixed by an automorphism `φ` of `Ω` comes from a Borel subgroup
over the fixed field `E` of `φ`. If `φ` only carries `B` to a conjugate `c B c⁻¹`, and the equation
`φ(h) c = h` has a solution `h ∈ G(Ω)`, then `h B h⁻¹` is fixed by `φ`, and `G_E` still has a Borel
subgroup. When `φ` is a Frobenius automorphism, the solution `h` comes from Lang's theorem.

Any two Borel subgroups over an algebraically closed field are conjugate. Hence, if `k` is a perfect
field and `G` has a Borel subgroup over a finite extension of `k`, there is a Borel subgroup over a
finite Galois extension `L` whose Galois conjugates are all conjugate to it by points of `G(L)`.

## Main results

* `TauCeti.HopfIdeal.isBorel_mapScalarsHopfIdeal_iff`: being a Borel subgroup is invariant under
  base change along a homomorphism of fields over `k`.
* `TauCeti.HopfIdeal.IsBorel.exists_isBorel_of_mapScalarsHopfIdeal_eq_conjugate`: descent of a
  Borel subgroup along one automorphism which carries it to a conjugate.
* `TauCeti.HopfIdeal.IsBorel.exists_isGalois_mapScalarsHopfIdeal_eq_conjugate`: a Borel subgroup
  over a finite Galois extension whose Galois conjugates are conjugate over that extension.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11 and §16.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.HopfIdeal

universe u

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]

/-- **Borel subgroups are detected after any extension of fields.** A closed subgroup of `G_K` is a
Borel subgroup exactly when its base change along a homomorphism `f : K → L` of fields over the
commutative ring `k` is a Borel subgroup of `G_L`.

As a `simp` lemma this is tried before the subterms are simplified, because `isBorel_iff` unfolds
`IsBorel` afterwards. -/
@[simp↓]
theorem isBorel_mapScalarsHopfIdeal_iff {K L : Type u} [Field K] [Field L] [Algebra k K]
    [Algebra k L] (f : K →ₐ[k] L) {B : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)} :
    IsBorel L (CommHopfAlgCat.baseChange (K := L) H) (CommHopfAlgCat.mapScalarsHopfIdeal f B) ↔
      IsBorel K (CommHopfAlgCat.baseChange (K := K) H) B := by
  let _ : Algebra K L := f.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have h : IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H)
      (CommHopfAlgCat.mapScalarsHopfIdeal f B) ↔
        IsBorelOver L (CommHopfAlgCat.baseChange (K := L) (CommHopfAlgCat.baseChange (K := K) H))
          (CommHopfAlgCat.baseChangeHopfIdeal (K := L) B) := by
    rw [CommHopfAlgCat.mapScalarsHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso f
      f.algebraMap_toAlgebra_apply]
    exact IsBorelOver.comapOfIso_iff _ (CommHopfAlgCat.baseChangeTowerIso (E := K) k L H).symm
  rw [← isBorelOver_iff_isBorel, h]
  exact ⟨fun hB ↦ hB.isBorel_of_baseChange, fun hB ↦ hB.isBorelOver.baseChange L⟩

/-- The base change of a Borel subgroup of `G_K` along a homomorphism `f : K → L` of fields over
`k` is a Borel subgroup of `G_L`. -/
theorem IsBorel.mapScalarsHopfIdeal {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (f : K →ₐ[k] L) {B : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)}
    (hB : IsBorel K (CommHopfAlgCat.baseChange (K := K) H) B) :
    IsBorel L (CommHopfAlgCat.baseChange (K := L) H) (CommHopfAlgCat.mapScalarsHopfIdeal f B) :=
  (isBorel_mapScalarsHopfIdeal_iff f).mpr hB

/-- **Descent of a Borel subgroup along one automorphism.** Let `Ω / E` be an extension of fields
and `φ` an automorphism of `Ω` over `E` with fixed field `E`, and let `B` be a Borel subgroup of
`G_Ω`. Suppose that `φ` carries `B` to its conjugate by `c ∈ G(Ω)`, and that `φ(h) c = h` for some
`h ∈ G(Ω)`. Then `G_E` has a Borel subgroup. -/
theorem IsBorel.exists_isBorel_of_mapScalarsHopfIdeal_eq_conjugate {E Ω : Type u} [Field E]
    [Field Ω] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] {φ : Ω ≃ₐ[E] Ω}
    (hφ : ∀ x, φ x = x → x ∈ Set.range (algebraMap E Ω))
    {B : HopfIdeal Ω (CommHopfAlgCat.baseChange (K := Ω) H)}
    (hB : IsBorel Ω (CommHopfAlgCat.baseChange (K := Ω) H) B) {c h : WithConv (H →ₐ[k] Ω)}
    (hc : CommHopfAlgCat.mapScalarsHopfIdeal ((φ : Ω →ₐ[E] Ω).restrictScalars k) B =
      B.conjugate (AlgHom.baseChangePointsMulEquiv c))
    (hh : AlgHom.mapValue ((φ : Ω →ₐ[E] Ω).restrictScalars k) h * c = h) :
    ∃ I : HopfIdeal E (CommHopfAlgCat.baseChange (K := E) H),
      IsBorel E (CommHopfAlgCat.baseChange (K := E) H) I := by
  have hstable : CommHopfAlgCat.mapScalarsHopfIdeal ((φ : Ω →ₐ[E] Ω).restrictScalars k)
      (B.conjugate (AlgHom.baseChangePointsMulEquiv h)) =
        B.conjugate (AlgHom.baseChangePointsMulEquiv h) := by
    rw [CommHopfAlgCat.mapScalarsHopfIdeal_conjugate, hc, ← conjugate_mul, ← map_mul, hh]
  obtain ⟨I, hI⟩ := CommHopfAlgCat.exists_mapScalarsHopfIdeal_toAlgHom_eq hφ hstable
  refine ⟨I, (isBorel_mapScalarsHopfIdeal_iff (IsScalarTower.toAlgHom k E Ω)).mp ?_⟩
  rw [hI]
  exact hB.conjugate _

end CommRing

/-- **A Borel subgroup over a finite Galois extension whose Galois conjugates are conjugate.** Let
`G` be an affine group of finite type over a perfect field `k` which has a Borel subgroup over some
finite extension of `k`. Then there are a finite Galois extension `L / k` and a Borel subgroup `B`
of `G_L` such that for every `σ ∈ Gal(L / k)`, the Borel subgroup `σ(B)` is the conjugate of `B` by
a point of `G(L)`. -/
theorem IsBorel.exists_isGalois_mapScalarsHopfIdeal_eq_conjugate {k : Type u} [Field k]
    [PerfectField k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {K : Type u}
    [Field K] [Algebra k K] [FiniteDimensional k K]
    {B₀ : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)}
    (hB₀ : IsBorel K (CommHopfAlgCat.baseChange (K := K) H) B₀) :
    ∃ (L : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k L)
      (_ : IsGalois k L) (B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)),
      IsBorel L (CommHopfAlgCat.baseChange (K := L) H) B ∧
        ∀ σ : L →ₐ[k] L, ∃ g : WithConv (H →ₐ[k] L),
          CommHopfAlgCat.mapScalarsHopfIdeal σ B =
            B.conjugate (AlgHom.baseChangePointsMulEquiv g) := by
  let Ω := AlgebraicClosure k
  let j : K →ₐ[k] Ω := IsAlgClosed.lift
  -- over `Ω`, the base changes of `B₀` along all embeddings of `K` are conjugate
  have hconj (f : K →ₐ[k] Ω) : ∃ g : WithConv (H →ₐ[k] Ω),
      (CommHopfAlgCat.mapScalarsHopfIdeal j B₀).conjugate (AlgHom.baseChangePointsMulEquiv g) =
        CommHopfAlgCat.mapScalarsHopfIdeal f B₀ := by
    obtain ⟨g, hg⟩ := IsBorelOverAlgClosed.exists_conjugate_eq
      (isBorelOver_iff_isBorelOverAlgClosed.mp (hB₀.mapScalarsHopfIdeal j).isBorelOver)
      (isBorelOver_iff_isBorelOverAlgClosed.mp (hB₀.mapScalarsHopfIdeal f).isBorelOver)
    exact ⟨AlgHom.baseChangePointsMulEquiv.symm g, by rwa [MulEquiv.apply_symm_apply]⟩
  choose g hg using hconj
  choose E hE hgE using fun f ↦ AlgHom.exists_finiteDimensional_mem_range_mapValue k (g f)
  -- a finite Galois extension over which all these conjugating elements are defined
  let M : IntermediateField k Ω := j.fieldRange ⊔ ⨆ f, E f
  have : FiniteDimensional k j.fieldRange := .equiv j.equivFieldRange.toLinearEquiv
  have : FiniteDimensional k ↥(⨆ f, E f) := IntermediateField.finiteDimensional_iSup_of_finite
  let L : IntermediateField k Ω := IntermediateField.normalClosure k M Ω
  have hML : M ≤ L := M.le_normalClosure
  have hjL (x : K) : j x ∈ L := hML (le_sup_left (a := j.fieldRange) ⟨x, rfl⟩)
  let i : K →ₐ[k] L := j.codRestrict L.toSubalgebra hjL
  -- `L.val` and `L.toSubalgebra.val` are the same inclusion by definition
  have hi : L.val.comp i = j := AlgHom.ext fun _ ↦ rfl
  refine ⟨L, inferInstance, ⟨⟩, CommHopfAlgCat.mapScalarsHopfIdeal i B₀,
    hB₀.mapScalarsHopfIdeal i, fun σ ↦ ?_⟩
  let f : K →ₐ[k] Ω := L.val.comp (σ.comp i)
  obtain ⟨γ, hγ⟩ := AlgHom.range_mapValue_intermediateField_mono
    (((le_iSup E f).trans le_sup_right).trans hML) (hgE f)
  -- the inclusion of `L` is the structure map of `Ω` over `L`
  have hval : IsScalarTower.toAlgHom k L Ω = L.val := AlgHom.ext fun _ ↦ rfl
  have hL : L.val.toRingHom.FaithfullyFlat := by
    rw [← hval]
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  rw [hval] at hγ
  refine ⟨γ, CommHopfAlgCat.mapScalarsHopfIdeal_injective hL ?_⟩
  have hσ : CommHopfAlgCat.mapScalarsHopfIdeal L.val
      (CommHopfAlgCat.mapScalarsHopfIdeal σ (CommHopfAlgCat.mapScalarsHopfIdeal i B₀)) =
        CommHopfAlgCat.mapScalarsHopfIdeal f B₀ := by
    rw [CommHopfAlgCat.mapScalarsHopfIdeal_mapScalarsHopfIdeal,
      CommHopfAlgCat.mapScalarsHopfIdeal_mapScalarsHopfIdeal, AlgHom.comp_assoc]
  rw [hσ, ← hg, ← hγ, CommHopfAlgCat.mapScalarsHopfIdeal_conjugate,
    CommHopfAlgCat.mapScalarsHopfIdeal_mapScalarsHopfIdeal, hi]

end TauCeti.HopfIdeal
