/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The Jacobson radical of a monoid algebra under coefficient and group maps

When the monoid algebra `O[G]` is integral over `O`, for instance when the monoid `G` is finite, the
extension of an ideal in the Jacobson radical of `O` lies in the Jacobson radical of `O[G]`
(`Ideal.map_le_ringJacobson_of_isIntegral`).

On the group side, let `f : G →* H` be a group homomorphism whose kernel `N` is a finite `p`-group,
and let `k` be a field of characteristic `p`. Then the kernel of the induced map `k[G] → k[H]` lies
in the Jacobson radical of `k[G]`. Indeed `N` is normal and acts trivially on every simple
`k[G]`-module (`IsPGroup.of_smul_eq_self_of_isSimpleModule`), and the action of `k[G]` on a module
on which `N` acts trivially factors through the image in `k[H]`. Combining the two maps, for a
ring `O` over which `O[G]` is integral and a surjection `O → k` with kernel in the radical of `O`,
the kernel of `O[G] → k[H]` lies in the radical of `O[G]`: for finite `G` this is the finite-level
form of the description of the Jacobson radical of an Iwasawa algebra through a finite quotient by
an open pro-`p` subgroup.

## Main results

* `TauCeti.MonoidAlgebra.ker_mapRingHom_le_jacobson`: the kernel of a coefficient map
  `O[G] → k[G]` lies in the Jacobson radical when the kernel of `O → k` does and `O[G]` is integral
  over `O`; for instance when `O` is a local ring, `k` its residue field and `G` is finite.
* `TauCeti.MonoidAlgebra.smul_eq_zero_of_mapDomainRingHom_eq_zero`: an element of `k[G]` with zero
  image in `k[H]` acts by zero on every module on which the kernel of `G →* H` acts trivially.
* `TauCeti.MonoidAlgebra.ker_mapDomainRingHom_le_jacobson`: over a field of characteristic `p`,
  the kernel of `k[G] → k[H]` lies in the Jacobson radical when the kernel of `G →* H` is a finite
  `p`-group.
* `TauCeti.MonoidAlgebra.ker_mapDomainRingHom_comp_mapRingHom_le_jacobson`: the kernel of the
  composite `O[G] → k[G] → k[H]` lies in the Jacobson radical of `O[G]`.

## References

* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Chapitre II, (2.2.2).
-/

public section

namespace TauCeti.MonoidAlgebra

section Coefficients

variable {O k G : Type*} [CommRing O] [Semiring k] [Monoid G]
  [Algebra.IsIntegral O (MonoidAlgebra O G)]

/-- The kernel of the coefficient map `O[G] → k[G]` along `φ : O →+* k` lies in the Jacobson
radical of `O[G]` whenever `ker φ` lies in the Jacobson radical of `O` and `O[G]` is integral over
`O`, for instance for a finite monoid `G`: that kernel is the extension of `ker φ` to `O[G]`. -/
theorem ker_mapRingHom_le_jacobson {φ : O →+* k} (hφ : RingHom.ker φ ≤ Ring.jacobson O) :
    RingHom.ker (MonoidAlgebra.mapRingHom G φ) ≤ Ring.jacobson (MonoidAlgebra O G) := by
  intro x hx
  rw [RingHom.mem_ker, mapRingHom_eq_zero_iff, ← Ideal.mem_map_algebraMap_iff] at hx
  exact Ideal.map_le_ringJacobson_of_isIntegral hφ hx

end Coefficients

section GroupMap

variable {k G H : Type*} [Group G] [Group H]

/-- **The action of `k[G]` factors through `k[H]` on modules killed by the kernel.** Let
`f : G →* H` be a group homomorphism and `M` a `k[G]`-module on which every element of the kernel
of `f` acts trivially. Then an element of `k[G]` whose image in `k[H]` vanishes acts by zero on
`M`. -/
theorem smul_eq_zero_of_mapDomainRingHom_eq_zero [Semiring k] (f : G →* H) {M : Type*}
    [AddCommMonoid M] [Module (MonoidAlgebra k G) M]
    (hM : ∀ n ∈ f.ker, ∀ m : M, MonoidAlgebra.of k G n • m = m) {x : MonoidAlgebra k G}
    (hx : MonoidAlgebra.mapDomainRingHom k f x = 0) (m : M) : x • m = 0 := by
  have : Nonempty G := ⟨1⟩
  -- Each group element acts on `M` as the chosen preimage `s (f g)` of its image.
  let s : H → G := Function.invFun f
  have key (y : MonoidAlgebra k G) :
      y • m = MonoidAlgebra.mapDomain s (MonoidAlgebra.mapDomain f y) • m := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [add_smul, hy, hz, MonoidAlgebra.mapDomain_add,
        MonoidAlgebra.mapDomain_add, add_smul]
    | single g r =>
      have hn : (s (f g))⁻¹ * g ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, Function.invFun_eq (f := ⇑f) ⟨g, rfl⟩,
          inv_mul_cancel]
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
      calc MonoidAlgebra.single g r • m
          = (MonoidAlgebra.single (s (f g)) r * MonoidAlgebra.of k G ((s (f g))⁻¹ * g)) • m := by
            rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_inv_cancel_left,
              mul_one]
        _ = MonoidAlgebra.single (s (f g)) r • m := by rw [mul_smul, hM _ hn]
  rw [key, ← MonoidAlgebra.mapDomainRingHom_apply, hx, MonoidAlgebra.mapDomain_zero, zero_smul]

/-- **The kernel of `k[G] → k[H]` is radical when `ker (G →* H)` is a finite `p`-group.** Over a
field `k` of characteristic `p`, if the kernel of the group homomorphism `f : G →* H` is a finite
`p`-group, then the kernel of the induced map `k[G] → k[H]` lies in the Jacobson radical of `k[G]`.
Neither `G` nor `H` need be finite, and `f` need not be surjective. -/
theorem ker_mapDomainRingHom_le_jacobson [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (f : G →* H) [Finite f.ker] (hf : IsPGroup p f.ker) :
    RingHom.ker (MonoidAlgebra.mapDomainRingHom k f) ≤ Ring.jacobson (MonoidAlgebra k G) := by
  intro x hx
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro 𝔪 h𝔪
  -- The kernel of `f` acts trivially on the simple module `k[G] ⧸ 𝔪`, so `x` kills the class
  -- of `1` there.
  have : IsSimpleModule (MonoidAlgebra k G) (MonoidAlgebra k G ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  have h := smul_eq_zero_of_mapDomainRingHom_eq_zero f
    (fun n hn m ↦ hf.of_smul_eq_self_of_isSimpleModule (MonoidAlgebra k G ⧸ 𝔪) hn m) hx
    (Submodule.Quotient.mk 1)
  rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h

/-- **The kernel of `O[G] → k[H]` is radical.** Let `G` be a group whose group algebra `O[G]` is
integral over `O` (for instance a finite group), `φ : O →+* k` a surjection onto a field of
characteristic `p` whose kernel lies in the Jacobson radical of `O` (for instance the residue map of
a local ring), and `f : G →* H` a group homomorphism whose kernel is a finite `p`-group. Then the
kernel of the composite `O[G] → k[G] → k[H]` lies in the Jacobson radical of `O[G]`. -/
theorem ker_mapDomainRingHom_comp_mapRingHom_le_jacobson {O : Type*} [CommRing O] [Field k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra.IsIntegral O (MonoidAlgebra O G)] {φ : O →+* k}
    (hφ : Function.Surjective φ) (hφJ : RingHom.ker φ ≤ Ring.jacobson O) (f : G →* H)
    [Finite f.ker] (hf : IsPGroup p f.ker) :
    RingHom.ker ((MonoidAlgebra.mapDomainRingHom k f).comp (MonoidAlgebra.mapRingHom G φ)) ≤
      Ring.jacobson (MonoidAlgebra O G) := by
  -- The coefficient map is surjective with radical kernel, so the radical of `O[G]` is the
  -- preimage of the radical of `k[G]`, which contains the kernel of `k[G] → k[H]`.
  have hsurj : Function.Surjective (MonoidAlgebra.mapRingHom G φ) := by
    rw [MonoidAlgebra.coe_mapRingHom]
    exact MonoidAlgebra.map_surjective φ.toAddMonoidHom hφ
  rw [← RingHom.comap_ker, ← Ring.comap_jacobson_of_ker_le hsurj (ker_mapRingHom_le_jacobson hφJ)]
  exact Ideal.comap_mono (ker_mapDomainRingHom_le_jacobson f hf)

end GroupMap

end TauCeti.MonoidAlgebra
