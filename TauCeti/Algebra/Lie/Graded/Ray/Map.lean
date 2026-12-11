/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Ray.Splitting
public import TauCeti.Algebra.PositiveDegrees.Ray.Map

/-!
# Maps of completed ray subgroups

A graded Lie homomorphism carrying the actual degrees of a supported ray into another
supported ray induces a homomorphism of their completed BCH subgroups, with the original
cutoff modulus. In a free target degree lattice the target supported ray can be taken to be
the ray of the image of the source generator. With the degree datum fixed, the resulting
homomorphism commutes with the homogeneous splitting of a label.

Adapted from `Mei/Algebra/Lie/BCH/Ray/Map.lean` and
`Mei/Geometry/ScatteringDiagram/KS/IndexedWall/Splitting.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace TauCeti.GradedLieHom

section Lie

variable {N M R L L' : Type*} [AddCommGroup N] [AddCommGroup M] [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  {d : PositiveDegrees N} {e : PositiveDegrees M} {T : PositiveDegreeMap d e}
  {ℒ : N → Submodule R L} {ℳ : M → Submodule R L'}
  [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℳ ℳ]
  {w : SupportedRay d} {v : SupportedRay e}

/-- A graded homomorphism maps a ray Lie algebra into the target ray Lie algebra when
the degree map carries every actual degree of the first ray into the second ray. -/
theorem map_rayLieSubalgebra_le (f : GradedLieHom T ℒ ℳ)
    (hT : ∀ n ∈ w.rayDegrees, T n ∈ v.rayDegrees) :
    (rayLieSubalgebra ℒ w).map f.toLieHom ≤ rayLieSubalgebra ℳ v := by
  apply LieSubalgebra.map_le_iff_le_comap.mpr
  apply (rayLieSubalgebra_le_iff ℒ w _).mpr
  intro n hn x hx
  exact le_rayLieSubalgebra ℳ (hT n hn) (f.map_mem hx)

end Lie

universe u

variable {N M P : Type*} {L L' L'' : Type u}
  [AddCommGroup N] [AddCommGroup M] [AddCommGroup P] [DecidableEq N] [DecidableEq M] [DecidableEq P]
  [LieRing L] [LieAlgebra ℚ L] [LieRing L'] [LieAlgebra ℚ L'] [LieRing L''] [LieAlgebra ℚ L'']
  {d : PositiveDegrees N} {e : PositiveDegrees M} {p : PositiveDegrees P}
  {T : PositiveDegreeMap d e} {U : PositiveDegreeMap e p}
  {ℒ : N → Submodule ℚ L} {ℳ : M → Submodule ℚ L'} {ℋ : P → Submodule ℚ L''}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  [GradedLieAlgebra ℳ] [IsPositiveGrading e ℳ]
  [GradedLieAlgebra ℋ] [IsPositiveGrading p ℋ]
  {w : SupportedRay d} {v : SupportedRay e} {z : SupportedRay p}

/-- The completed homomorphism carries ray labels into the target ray subgroup. -/
theorem completedMap_mem_completedRaySubgroup (f : GradedLieHom T ℒ ℳ)
    (hT : ∀ n ∈ w.rayDegrees, T n ∈ v.rayDegrees)
    {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRaySubgroup ℒ w) :
    f.completedMap g ∈ e.completedRaySubgroup ℳ v := by
  refine (e.mem_completedRaySubgroup_iff ℳ).mpr fun k => ?_
  obtain ⟨x, hx, hq⟩ :=
    d.exists_mkQ_eq_log_projection_of_mem_completedRaySubgroup ℒ hg (T.modulus k)
  rw [projection_completedMap, LieHom.restrictScalars_self,
    BCHGroup.log_map (f.truncatedMap k le_rfl) (CompletedGroup.projection (T.modulus k) g), ← hq]
  have he := DFunLike.congr_fun (f.truncatedMap_mkQ k le_rfl) x
  rw [LieHom.comp_apply, LieHom.comp_apply, f.coe_toLieHom] at he
  rw [he, ← e.map_mkQ_rayLieSubalgebra ℳ v k, LieSubalgebra.mem_map]
  exact ⟨f x, f.map_rayLieSubalgebra_le hT ((LieSubalgebra.mem_map _ _ _).mpr ⟨x, hx, rfl⟩), rfl⟩

/-- The restriction of a completed graded homomorphism to a pair of supported rays. -/
noncomputable def completedRayMap (f : GradedLieHom T ℒ ℳ)
    (hT : ∀ n ∈ w.rayDegrees, T n ∈ v.rayDegrees) :
    d.completedRaySubgroup ℒ w →* e.completedRaySubgroup ℳ v :=
  (f.completedMap.domRestrict (d.completedRaySubgroup ℒ w)).codRestrict
    (e.completedRaySubgroup ℳ v)
    (fun g => f.completedMap_mem_completedRaySubgroup hT g.property)

/-- The map of completed ray subgroups acts by the ambient completed map. -/
@[simp]
theorem coe_completedRayMap_apply (f : GradedLieHom T ℒ ℳ)
    (hT : ∀ n ∈ w.rayDegrees, T n ∈ v.rayDegrees) (g : d.completedRaySubgroup ℒ w) :
    (f.completedRayMap hT g : e.completedBCHGroup ℳ) = f.completedMap g := (rfl)

/-- The identity graded map acts by the identity on the completed ray subgroup. -/
@[simp]
theorem completedRayMap_id :
    (id (d := d) ℒ).completedRayMap (w := w) (v := w)
      (fun _ hn => by simpa only [PositiveDegreeMap.id_apply] using hn) =
      MonoidHom.id (d.completedRaySubgroup ℒ w) := by
  ext g : 1
  apply Subtype.ext
  simp

/-- The maps of completed ray subgroups compose with the original cutoff moduli. -/
theorem completedRayMap_comp (g : GradedLieHom U ℳ ℋ) (f : GradedLieHom T ℒ ℳ)
    (hT : ∀ n ∈ w.rayDegrees, T n ∈ v.rayDegrees)
    (hU : ∀ n ∈ v.rayDegrees, U n ∈ z.rayDegrees) :
    (g.comp f).completedRayMap
      (fun n hn => by simpa only [PositiveDegreeMap.comp_apply] using hU (T n) (hT n hn)) =
      (g.completedRayMap hU).comp (f.completedRayMap hT) := by
  ext x : 1
  apply Subtype.ext
  simpa only [MonoidHom.comp_apply, coe_completedRayMap_apply] using
    DFunLike.congr_fun (completedMap_comp g f) (x : d.completedBCHGroup ℒ)

/-- Over a free target lattice, a completed ray label maps to its canonically reindexed ray. -/
theorem completedMap_mem_completedRaySubgroup_map [Module.Free ℤ M] (f : GradedLieHom T ℒ ℳ)
    {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRaySubgroup ℒ w) :
    f.completedMap g ∈ e.completedRaySubgroup ℳ (w.map T) :=
  f.completedMap_mem_completedRaySubgroup (fun _ hn => w.map_mem_rayDegrees T hn) hg

section SameDegree

variable {ℳ' : N → Submodule ℚ L'} [GradedLieAlgebra ℳ'] [IsPositiveGrading d ℳ']
  (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ')

/-- A fixed-degree coefficient map acts on each logarithmic coefficient by its original
Lie homomorphism. -/
@[simp]
theorem rayLogComponent_completedRayMap (g : d.completedRaySubgroup ℒ w)
    (n : w.rayDegrees) :
    (d.rayLogComponent ℳ'
      (f.completedRayMap (fun _ hn => by simpa only [PositiveDegreeMap.id_apply] using hn) g)
      n : L') = f (d.rayLogComponent ℒ g n) := by
  let k := (d.degree n).toNat
  have hn : d.degree n ≤ (k : ℤ) := Int.self_le_toNat _
  obtain ⟨x, _, hx⟩ :=
    d.exists_mkQ_eq_log_projection_of_mem_completedRaySubgroup ℒ g.property k
  have hx' : (d.degreeIdeal ℳ' k).mkQ (f x) =
      BCHGroup.log (L := d.truncatedLie ℳ' k)
        (CompletedGroup.projection k (f.completedMap g.val)) := by
    have hk : (PositiveDegreeMap.id d).modulus k ≤ k := by simp
    have he := DFunLike.congr_fun (f.truncatedMap_mkQ k hk) x
    simp only [LieHom.comp_apply, f.coe_toLieHom] at he
    let a : BCHGroup (d.truncatedLie ℒ k) := CompletedGroup.projection k g.val
    calc
      _ = f.truncatedMap k hk ((d.degreeIdeal ℒ k).mkQ x) := he.symm
      _ = f.truncatedMap k hk (BCHGroup.log a) := congrArg _ hx
      _ = BCHGroup.log (BCHGroup.map (f.truncatedMap k hk) a) :=
        (BCHGroup.log_map _ a).symm
      _ = _ := congrArg (BCHGroup.log (L := d.truncatedLie ℳ' k)) (by
        rw [f.projection_completedMap_of_le hk g.val, LieHom.restrictScalars_self])
  rw [d.rayLogComponent_eq_decompose ℳ' _ _ hn (by rwa [coe_completedRayMap_apply]),
    d.rayLogComponent_eq_decompose ℒ _ _ hn hx]
  exact (DirectSum.map_decompose_shift ℒ ℳ' f.toLieHom.toLinearMap.toAddMonoidHom
    _root_.id Function.injective_id (fun _ _ h => by simpa using f.map_mem h) n x).symm

/-- Homogeneous splitting commutes with fixed-degree coefficient maps. -/
@[simp]
theorem completedRayMap_completedRayFactor (g : d.completedRaySubgroup ℒ w)
    (n : w.rayDegrees) :
    f.completedRayMap (fun _ hn => by simpa only [PositiveDegreeMap.id_apply] using hn)
        (d.completedRayFactor ℒ g n) =
      d.completedRayFactor ℳ' (f.completedRayMap
        (fun _ hn => by simpa only [PositiveDegreeMap.id_apply] using hn) g) n := by
  refine Subtype.ext (CompletedGroup.ext fun k => ?_)
  rw [coe_completedRayMap_apply, projection_completedMap, LieHom.restrictScalars_self,
    d.projection_completedRayFactor ℒ, BCHGroup.map_exp,
    d.projection_completedRayFactor ℳ', f.rayLogComponent_completedRayMap]
  exact congrArg BCHGroup.exp
    (DFunLike.congr_fun (f.truncatedMap_mkQ k le_rfl) (d.rayLogComponent ℒ g n : L))

end SameDegree

end TauCeti.GradedLieHom
