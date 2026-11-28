/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.Jacobson.LeftPerfect
import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Projective covers of modules over left perfect rings

Every left module over a left perfect ring has a projective cover. The radical quotient of the
module is a direct sum of simple modules. Take the sum of their projective covers and lift the
resulting map to the module. Left T-nilpotence makes the radical multiple of the target
superfluous, so the lift is surjective. The kernel is contained in the radical multiple of the
source, which is also superfluous.

The covering module can be realized inside any projective presentation, in particular the free
module on the underlying set of the target. Semiprimary rings are left perfect, so the result
applies to any module over a finite-dimensional algebra over a field.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Lemma 2.6 and Theorem P, (1) ⇒ (2).
* T. Y. Lam, *A First Course in Noncommutative Rings*, Proposition 24.12, applied to the
  opposite ring.
-/

public section

namespace TauCeti

universe u v w

variable {R : Type u} [Ring R]

private theorem ker_lmap_le_jacobson_smul_top [IsSemilocalRing R] {ι : Type*}
    {P S : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    {p : ∀ i, P i →ₗ[R] S i} (hp : ∀ i, IsProjectiveCover (p i)) :
    LinearMap.ker (DirectSum.lmap p) ≤ Ring.jacobson R • (⊤ : Submodule R (Π₀ i, P i)) := by
  classical
  intro x hx
  have hcoordinate (i : ι) : x i ∈ Ring.jacobson R • (⊤ : Submodule R (P i)) := by
    rw [← Module.jacobson_eq_smul_top_of_isSemilocalRing]
    apply (hp i).ker_le_jacobson
    rw [LinearMap.mem_ker, ← DirectSum.lmap_apply, LinearMap.mem_ker.mp hx, DFinsupp.zero_apply]
  rw [← LinearMap.id_apply (R := R) x, ← DFinsupp.lsum_lsingle ℕ]
  refine Submodule.dfinsuppSumAddHom_mem _ _ _ fun i _ ↦ ?_
  exact Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) (DFinsupp.lsingle i) (hcoordinate i)

private theorem exists_projective_surjection_to_head [IsSemiperfectRing R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Projective R P)
      (p : P →ₗ[R] M ⧸ Ring.jacobson R • (⊤ : Submodule R M)),
      Function.Surjective p ∧ LinearMap.ker p ≤ Ring.jacobson R • (⊤ : Submodule R P) := by
  classical
  let Mbar := M ⧸ Ring.jacobson R • (⊤ : Submodule R M)
  have : IsSemisimpleModule R Mbar := isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) M
  obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R Mbar
  have : ∀ i : s, IsSimpleModule R ↥i.val := hs
  choose P _ _ p hp using fun i : s ↦
    exists_isProjectiveCover_of_isSimpleModule_of_isSemiperfectRing (R := R) (↥i.val)
  have : ∀ i, Module.Projective R (P i) := fun i ↦ (hp i).projective
  let q := DirectSum.lmap p
  refine ⟨Π₀ i, P i, inferInstance, inferInstance, inferInstance, e.symm.toLinearMap ∘ₗ q,
    e.symm.surjective.comp ((DirectSum.lmap_surjective p).mpr fun i ↦ (hp i).surjective), ?_⟩
  intro x hx
  exact ker_lmap_le_jacobson_smul_top hp
    (LinearMap.mem_ker.mpr (e.symm.injective (by simpa using LinearMap.mem_ker.mp hx)))

private theorem exists_cover_of_isLeftPerfectRing [IsLeftPerfectRing R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (p : P →ₗ[R] M),
      IsProjectiveCover p := by
  let L := Ring.jacobson R • (⊤ : Submodule R M)
  have hJ := IsLeftPerfectRing.isLeftTNilpotent_jacobson (R := R)
  obtain ⟨P, _, _, _, p, hp, hker⟩ := exists_projective_surjection_to_head (R := R) M
  obtain ⟨f, hf⟩ := Module.projective_lifting_property L.mkQ p L.mkQ_surjective
  refine ⟨P, inferInstance, inferInstance, f, ⟨inferInstance, ?_, ?_⟩⟩
  · have hmap : (LinearMap.range f).map L.mkQ = ⊤ := by
      rw [← LinearMap.range_comp, hf, LinearMap.range_eq_top.mpr hp]
    exact LinearMap.range_eq_top.mp <|
      hJ.isSuperfluous_smul_top.eq_top_of_sup_eq_top ((Submodule.map_mkQ_eq_top _ _).mp hmap)
  · refine hJ.isSuperfluous_smul_top.mono ((LinearMap.ker_le_ker_comp f L.mkQ).trans ?_)
    rwa [hf]

/-- Over a left perfect ring, any surjection from a projective module restricts to a projective
cover on a submodule of its source. -/
theorem exists_isProjectiveCover_comp_subtype [IsLeftPerfectRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N]
    [Module R N] [Module.Projective R N] (p : N →ₗ[R] M) (hp : Function.Surjective p) :
    ∃ P : Submodule R N, IsProjectiveCover (p ∘ₗ P.subtype) := by
  obtain ⟨P, _, _, f, hf⟩ := exists_cover_of_isLeftPerfectRing (R := R) M
  exact hf.exists_isProjectiveCover_comp_subtype hp

/-- Every module over a left perfect ring has a projective cover, realized in the free module on
the underlying set of the target. -/
theorem exists_isProjectiveCover (R : Type u) [Ring R] [IsLeftPerfectRing R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ P : Submodule R (M →₀ R),
      IsProjectiveCover (Finsupp.linearCombination R id ∘ₗ P.subtype) :=
  exists_isProjectiveCover_comp_subtype _ (Finsupp.linearCombination_id_surjective R M)

/-- Every module over a ring finite over an Artinian ring has a projective cover. Here `K` is an
Artinian ring acting on `A` compatibly with its multiplication, with `A` finite as a `K`-module. -/
theorem exists_isProjectiveCover_of_finite (K : Type w) [Ring K] [IsArtinianRing K] (A : Type u)
    [Ring A] [Module K A] [IsScalarTower K A A] [Module.Finite K A] (V : Type v) [AddCommGroup V]
    [Module A V] :
    ∃ P : Submodule A (V →₀ A),
      IsProjectiveCover (Finsupp.linearCombination A id ∘ₗ P.subtype) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  exact exists_isProjectiveCover A V

end TauCeti
