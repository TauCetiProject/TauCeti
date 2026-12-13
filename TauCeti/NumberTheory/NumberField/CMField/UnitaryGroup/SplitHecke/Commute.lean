/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.DisjointPlaces
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Commutation of the split Hecke operators

Let `w` be a split finite place of a CM field `E`, `ι_w : GL_n(E_w) → G_f` the embedding into the
finite adelic unitary group (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) and `T_{w,j}` the
Hecke operators (`Representation.splitHeckeOperator`) of a representation `ρ` of `G_f`. On vectors
`v` spherical at `w`:

* the double coset operators of `ρ ∘ ι_w` for `GL_n(𝒪_w)` commute with each other (Gelfand's trick,
  `Representation.doubleCosetOperator_apply_comm_integralGL`);
* `T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v` for every split place `u`. For `u ∈ {w, conj w}` both
  operators are double coset operators of `ρ ∘ ι_w`, since `ι_w` and `ι_{conj w}` have the same
  image and `K_w = K_{conj w}`; for `u` outside `{w, conj w}` the operators commute on all of `W`
  (`Representation.commute_splitHeckeOperator_of_disjoint`).

## Main results

* `Representation.splitSphericalVectors_eq_of_pair_eq`
* `Representation.doubleCosetOperator_comp_ofSplitPlace_apply`
* `Representation.doubleCosetOperator_comp_ofSplitPlace_apply_comm`
* `Representation.exists_splitHeckeOperator_apply_eq_doubleCosetOperator_of_pair_eq`
* `Representation.splitHeckeOperator_apply_splitHeckeOperator_apply_comm`
* `Representation.commute_splitHeckeOperatorRestrict`: the operators `T_{w,j}` restricted to the
  vectors of a level `K` that contains `K_w` and is integral at `w` and `conj w`
  (`Representation.splitHeckeOperatorRestrict`) commute.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), 3.3.3.

## Attribution

`Representation.splitHeckeOperator_apply_splitHeckeOperator_apply_comm` is ported from
`New.heckeSplit_comm` in `src/Lib/Weil/Unramified/SplitHecke.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- The vectors spherical at `u` and at `w` agree when `{u, conj u} = {w, conj w}`. -/
theorem splitSphericalVectors_eq_of_pair_eq {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hP : ({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace}) :
    ρ.splitSphericalVectors u hu = ρ.splitSphericalVectors w hw := by
  ext x
  simp only [mem_splitSphericalVectors_iff, sphericalSubgroup_eq, hP]

/-- On vectors spherical at `w`, the double coset operator `[K g K]` of `ρ ∘ ι_w`, for
`K = GL_n(𝒪_w)`, is the double coset operator `[K_w ι_w(g) K_w]` of `ρ`. -/
theorem doubleCosetOperator_comp_ofSplitPlace_apply (hv : v ∈ ρ.splitSphericalVectors w hw)
    (g : GL (Fin n) (w.adicCompletion E)) :
    doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g v =
      ρ.doubleCosetOperator (sphericalSubgroup E (Fin n) w hw)
        (ofSplitPlace E (Fin n) w hw g) v := by
  have hK : (sphericalSubgroup E (Fin n) w hw).comap (ofSplitPlace E (Fin n) w hw) =
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    Subgroup.ext fun _ ↦ ofSplitPlace_mem_sphericalSubgroup_iff hw
  have hrange : sphericalSubgroup E (Fin n) w hw ≤ (ofSplitPlace E (Fin n) w hw).range :=
    (sphericalSubgroup_eq hw).trans_le
      (inf_le_right.trans (range_ofSplitPlace_eq_supportedOn hw).ge)
  have hv' : v ∈ weightSpace (ρ.comp (sphericalSubgroup E (Fin n) w hw).subtype) 1 :=
    mem_weightSpace.2 fun k ↦ by simpa using (mem_splitSphericalVectors_iff hw).1 hv k k.property
  rw [← hK]
  exact doubleCosetOperator_comp_apply _ hrange g hv'

/-- **Gelfand's trick at a split place.** On vectors spherical at `w`, the double coset operators
`[K g K]` and `[K g' K]` of `ρ ∘ ι_w`, for `K = GL_n(𝒪_w)`, commute. -/
theorem doubleCosetOperator_comp_ofSplitPlace_apply_comm (hv : v ∈ ρ.splitSphericalVectors w hw)
    (g g' : GL (Fin n) (w.adicCompletion E)) :
    doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g
        (doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
          (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g' v) =
      doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g'
        (doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
          (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g v) :=
  doubleCosetOperator_apply_comm_integralGL (w.adicCompletionIntegers E)
    (fun _ hk ↦ (mem_splitSphericalVectors_iff hw).1 hv _
      ((ofSplitPlace_mem_sphericalSubgroup_iff hw).2 hk)) g g'

/-- **`T_{u,j}` at a place of the pair of `w`.** If `{u, conj u} = {w, conj w}`, then on vectors
spherical at `w` the operator `T_{u,j}` is a double coset operator of `ρ ∘ ι_w` for
`GL_n(𝒪_w)`: `K_u = K_w`, and `ι_u` has the same image as `ι_w`. -/
theorem exists_splitHeckeOperator_apply_eq_doubleCosetOperator_of_pair_eq
    {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hP : ({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace}) (j : ℕ) :
    ∃ g, ∀ x ∈ ρ.splitSphericalVectors w hw, ρ.splitHeckeOperator u hu j x =
      doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g x := by
  have hK : sphericalSubgroup E (Fin n) u hu = sphericalSubgroup E (Fin n) w hw := by
    rw [sphericalSubgroup_eq, sphericalSubgroup_eq, hP]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (u.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (u.adicCompletion E) ϖ)
    ((IsFractionRing.injective _ _).ne hϖ.ne_zero)
  obtain ⟨g', hg'⟩ : ofSplitPlace E (Fin n) u hu (minusculeDiag π n j) ∈
      (ofSplitPlace E (Fin n) w hw).range := by
    rw [range_ofSplitPlace_eq_supportedOn hw, ← hP]
    exact ofSplitPlace_mem_supportedOn hu _
  refine ⟨g', fun x hx ↦ ?_⟩
  have hx' : x ∈ ρ.splitSphericalVectors u hu := by
    rwa [splitSphericalVectors_eq_of_pair_eq hw hu hP]
  rw [splitHeckeOperator_eq hu ρ hϖ (π := π) rfl,
    doubleCosetOperator_comp_ofSplitPlace_apply hu hx', hK, ← hg',
    doubleCosetOperator_comp_ofSplitPlace_apply hw hx]

/-- **Commutation of split Hecke operators.** For split places `w` and `u` and a vector `v`
spherical at `w`, `T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v`. -/
theorem splitHeckeOperator_apply_splitHeckeOperator_apply_comm {u : HeightOneSpectrum (𝓞 E)}
    (hu : u.conjPlace ≠ u) (hv : v ∈ ρ.splitSphericalVectors w hw) (i j : ℕ) :
    ρ.splitHeckeOperator w hw i (ρ.splitHeckeOperator u hu j v) =
      ρ.splitHeckeOperator u hu j (ρ.splitHeckeOperator w hw i v) := by
  by_cases hwu : u ∈ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))
  · -- on vectors spherical at `w`, `T_{u,j}` and `T_{w,i}` are double coset operators of `ρ ∘ ι_w`
    have hP : ({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace} := by
      rcases hwu with rfl | rfl
      · rfl
      · rw [conjPlace_conjPlace, Set.pair_comm]
    obtain ⟨g, hg⟩ :=
      exists_splitHeckeOperator_apply_eq_doubleCosetOperator_of_pair_eq (ρ := ρ) hw hu hP j
    obtain ⟨g', hg'⟩ :=
      exists_splitHeckeOperator_apply_eq_doubleCosetOperator_of_pair_eq (ρ := ρ) hw hw rfl i
    have hsph := splitSphericalVectors_eq_of_pair_eq (ρ := ρ) hw hu hP
    have hvu : v ∈ ρ.splitSphericalVectors u hu := by rwa [hsph]
    have hu_sph : ρ.splitHeckeOperator u hu j v ∈ ρ.splitSphericalVectors w hw := by
      rw [← hsph]
      exact splitHeckeOperator_apply_mem_splitSphericalVectors hu hvu j
    have hw_sph := splitHeckeOperator_apply_mem_splitSphericalVectors hw hv i
    rw [hg' _ hu_sph, hg _ hw_sph, hg v hv, hg' v hv]
    exact doubleCosetOperator_comp_ofSplitPlace_apply_comm hw hv g' g
  · -- `u` and `conj u` both lie outside `{w, conj w}`
    have hwu' : u.conjPlace ∉ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) := by
      rwa [← Set.mem_preimage (f := conjPlace), preimage_conjPlace_pair]
    exact LinearMap.congr_fun (commute_splitHeckeOperator_of_disjoint ρ hw hu
      (Set.disjoint_insert_right.2 ⟨hwu, Set.disjoint_singleton_right.2 hwu'⟩) i j).eq v

variable {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}

/-- The split Hecke operators at two split places commute on the vectors of a level `K` that
contains `K_w` and `K_u` and is integral at `w`, `conj w`, `u` and `conj u`. -/
theorem commute_splitHeckeOperatorRestrict {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K) (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace})
    (hKu : sphericalSubgroup E (Fin n) u hu ≤ K) (hK' : K ≤ integralOn E (Fin n) {u, u.conjPlace})
    (i j : ℕ) :
    Commute (ρ.splitHeckeOperatorRestrict hw hKw hK i)
      (ρ.splitHeckeOperatorRestrict hu hKu hK' j) :=
  LinearMap.ext fun v ↦ Subtype.ext <| by
    simpa using splitHeckeOperator_apply_splitHeckeOperator_apply_comm hw hu
      (weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le hw hKw v.property) i j

end Representation
