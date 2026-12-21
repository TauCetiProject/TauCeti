/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.TorusBorel
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel.Free

/-!
# The cohomology of the finite Borel constructions of a principal torus space

Let `T = (S¹)^ι` be the torus of a finite type `ι`, let `M` be a space with a continuous action of
`T`, and let `p : M → B` be a principal `T`-bundle given by its total space: `p` is invariant, and
every point of `B` lies in the base set of a trivialization `e` of `p` with
`e (t • v) = (p v, (e v).2 * t)`, as for the charts of `TauCeti.MapFiber.Atlas.principalBundle`.
Then `T` acts freely on `M`, and the fibres of `p` are the orbits.

The map `ETₙ ×_T M → B`, `[x, v] ↦ p v` (`TauCeti.ComplexProjectiveSpace.torusBorelLift`), is
then locally trivial with fibre `ETₙ = (S²ⁿ⁺¹)^ι`
(`TauCeti.ComplexProjectiveSpace.exists_trivialization_torusBorelLift`), so it is a Serre fibration
(`TauCeti.ComplexProjectiveSpace.mem_serreFibrations_torusBorelLift`). Its fibre `ETₙ` is
`2n`-connected (`TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_torusModel_of_lt`), so
the map is `(2n + 1)`-connected (`TauCeti.ComplexProjectiveSpace.isNConnected_torusBorelLift`).
Consequently, for every ring `R` and every module `A` of coefficients, pulling back along it is an
isomorphism

`Hᵐ(B; A) ≅ Hᵐ(ETₙ ×_T M; A)` for `m ≤ 2n`

(`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_torusBorelLift`), and injective for
`m = 2n + 1`. Since the maps `[x, v] ↦ p v` commute with the stage inclusions
(`TauCeti.ComplexProjectiveSpace.torusBorelLift_torusBorelInclusion`), this identifies the stable
value of the cohomology of the finite Borel constructions, the equivariant cohomology `H_Tᵐ(M; A)`,
with the cohomology of the quotient `B` of the free action. This is the base case of the
localization theorem for torus actions, whose proof starts from the fact that the equivariant
cohomology of a free torus space is the ordinary cohomology of its quotient.

The finite torus model `ETₘ → (CPᵐ)^ι` is itself a principal torus space, so
`Hᵐ'((CPᵐ)^ι; A) ≅ Hᵐ'(ETₙ ×_T ETₘ; A)` for `m' ≤ 2n`
(`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_torusBorelLift_torusModelProj`).

## Main results

* `TauCeti.ComplexProjectiveSpace.mem_serreFibrations_torusBorelLift`: the map
  `ETₙ ×_T M → B`, `[x, v] ↦ p v`, is a Serre fibration.
* `TauCeti.ComplexProjectiveSpace.isNConnected_torusBorelLift`: it is `(2n + 1)`-connected.
* `TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_torusBorelLift`: it induces
  isomorphisms on cohomology in degrees `m ≤ 2n`.
* `TauCeti.ComplexProjectiveSpace.mono_singularCohomologyMap_torusBorelLift`: it induces injections
  on cohomology in degrees `m ≤ 2n + 1`.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §§2–3 (the equivariant cohomology of a free action is that of its quotient).
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Set Topology

universe u

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type u} [Finite ι] {n : ℕ} {M : Type u} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {B : Type u} [TopologicalSpace B] {p : C(M, B)}
  (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
  (htriv : ∀ b, ∃ e : Trivialization (ι → sphere (0 : ℂ) 1) p, b ∈ e.baseSet ∧
    ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p v ∈ e.baseSet → (e (t • v)).2 = (e v).2 * t)

include htriv

variable (n) in
/-- **The Borel construction of a principal torus space is a Serre fibration over its quotient.**
The map `ETₙ ×_T M → B`, `[x, v] ↦ p v`, is a Serre fibration, with fibre `ETₙ = (S²ⁿ⁺¹)^ι`. -/
theorem mem_serreFibrations_torusBorelLift :
    TopCat.serreFibrations (_root_.TopCat.ofHom (torusBorelLift n p hp) :
      _root_.TopCat.of (TotalSpace M (TorusBorel ι n M)) ⟶ _root_.TopCat.of B) :=
  TopCat.mem_serreFibrations_of_exists_trivialization
    (exists_trivialization_torusBorelLift n hp htriv)

variable (n) in
/-- **The Borel construction of a principal torus space approximates its quotient.** The map
`ETₙ ×_T M → B`, `[x, v] ↦ p v`, is `(2n + 1)`-connected: it is a Serre fibration whose fibre
`ETₙ = (S²ⁿ⁺¹)^ι` is `2n`-connected. -/
theorem isNConnected_torusBorelLift : (torusBorelLift n p hp).IsNConnected (2 * n + 1) := by
  refine (TopCat.isNConnected_iff_of_mem_serreFibrations
    (mem_serreFibrations_torusBorelLift n hp htriv) _).2 fun b ↦ ?_
  -- Every fibre is homeomorphic to `ETₙ`, which is nonempty and `2n`-connected.
  obtain ⟨e, hb⟩ := exists_trivialization_torusBorelLift n hp htriv b
  -- The fibre of `TopCat.ofHom f` over `b` is the preimage `f ⁻¹' {b}`.
  let h : (TopCat.ofHom (torusBorelLift n p hp)).fiber b ≃ₜ
      (ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    (Homeomorph.setCongr (by ext; rw [mem_preimage, mem_preimage, TopCat.ofHom_apply])).trans
      (e.preimageSingletonHomeomorph hb)
  refine ⟨⟨h.symm fun _ ↦ ⟨_, (NormedSpace.sphere_nonempty.2 zero_le_one).some_mem⟩⟩,
    fun x k hk ↦ ?_⟩
  have := subsingleton_homotopyGroup_torusModel_of_lt (N := Fin k) (by simpa using hk) (h x)
  exact (HomotopyGroup.homeomorphEquiv h x).subsingleton

variable {R : Type u} [Ring R] {k : Type*} [Ring k] [Linear k (ModuleCat.{u} R)]
  {A : ModuleCat.{u} R}

variable (n R k A) in
/-- **The cohomology of the Borel construction of a principal torus space is that of its
quotient.** Pulling back along `ETₙ ×_T M → B`, `[x, v] ↦ p v`, is an isomorphism
`Hᵐ(B; A) ≅ Hᵐ(ETₙ ×_T M; A)` in every degree `m ≤ 2n`, for every coefficient ring `R` and every
`R`-module `A`. -/
theorem isIso_singularCohomologyMap_torusBorelLift {m : ℕ} (hm : m ≤ 2 * n) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom (torusBorelLift n p hp)) m) :=
  (isNConnected_torusBorelLift n hp htriv).isIso_singularCohomologyMap R k A (by omega)

variable (n R k A) in
/-- Pulling back along `ETₙ ×_T M → B`, `[x, v] ↦ p v`, is injective on cohomology in every degree
`m ≤ 2n + 1`. -/
theorem mono_singularCohomologyMap_torusBorelLift {m : ℕ} (hm : m ≤ 2 * n + 1) :
    Mono (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom (torusBorelLift n p hp)) m) :=
  (isNConnected_torusBorelLift n hp htriv).mono_singularCohomologyMap R k A hm

omit htriv in
variable (n R k A) in
/-- **The Borel construction of the finite torus model.** The torus acts freely on
`ETₘ = (S²ᵐ⁺¹)^ι` with quotient `(CPᵐ)^ι`, so pulling back along
`ETₙ ×_T ETₘ → (CPᵐ)^ι`, `[x, y] ↦ [y]`, is an isomorphism on cohomology in every degree
`m' ≤ 2n`. -/
theorem isIso_singularCohomologyMap_torusBorelLift_torusModelProj (m : ℕ) {m' : ℕ}
    (hm : m' ≤ 2 * n) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom (torusBorelLift n ⟨torusModelProj ι m, continuous_torusModelProj ι m⟩
        fun t y ↦ torusModelProj_op_smul t y)) m') := by
  refine isIso_singularCohomologyMap_torusBorelLift (n := n) (R := R) (k := k) (A := A)
    (hp := fun t y ↦ torusModelProj_op_smul t y) (htriv := fun b ↦ ?_) hm
  -- The charts of the finite torus model are equivariant.
  choose c hc using fun i ↦ exists_mem_affineOpen (b i)
  exact ⟨torusModelTrivialization c, by simpa [torusModelTrivialization_baseSet] using hc,
    fun t y hy ↦ torusModelTrivialization_snd_op_smul c hy t⟩

end TauCeti.ComplexProjectiveSpace
