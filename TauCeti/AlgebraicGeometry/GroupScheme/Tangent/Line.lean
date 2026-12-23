/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Torsion

/-!
# Tangent lines of a commutative group scheme with an action of a ring

Let `G` be a commutative group scheme over `S` with an action `ρ` of a semiring `O`, and
`s : Spec B ⟶ S`. The tangent vectors at the unit over `B` are the points of `G` over `B[ε]` that
reduce to the unit over `B`. A *tangent line* (`TauCeti.GroupScheme.IsTangentLine`) is an injective
homomorphism `L` from `B` to them, compatible with the substitutions `ε ↦ c ε`
(`TauCeti.AlgebraicGeometry.dualNumberScale`), on which `O` acts through a map `χ : O → B`, and
into which `ρ b` maps every tangent vector.

If `d` is coprime to `b` with `χ d = 0`, the kernel `K` of `ρ d` then has at most a line of
tangent vectors at each point: a tangent vector `v` of `K` at `o` differs from the constant one by
a tangent vector `w` of `G` at the unit killed by `ρ d`, so `w = ρ c (ρ b w)` lies in the line, and
`v` is a substitution `ε ↦ e ε` of one fixed point `v₀` of `K` over `B[ε]`.

A Lie chart with the signature condition gives a tangent line, by
`TauCeti.GroupScheme.IsLieChart.exists_isTangentLine_of_hasSignature`.

## Main results

* `TauCeti.GroupScheme.IsTangentLine`: an injective homomorphism `L` from `B` to the tangent
  vectors at the unit, compatible with the substitutions `ε ↦ c ε`, with `ρ a (L c) = L (χ a * c)`,
  such that `ρ b` maps every tangent vector into the image of `L`.
* `TauCeti.GroupScheme.IsTangentLine.exists_forall_eq_dualNumberScale_comp`: for `d` coprime to
  `b` with `χ d = 0`, every tangent vector of the kernel of `ρ d` at a point `o` is obtained from
  one point over `B[ε]` by a substitution `ε ↦ e ε`.
* `TauCeti.GroupScheme.IsTangentLine.exists_forall_snd_eq_zero`: if moreover `B` is a domain and
  the kernel is affine, `Spec A`, then at each point `o` one function `T ∈ A` has nonzero
  derivative along every nonzero tangent vector at `o`.

## Implementation notes

Adapted from `New.Variety.IsLieLine.exists_detects_tangent` in
`src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` of
leanprover-community/riemann-hypothesis, https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0). The source states this for the group scheme of an object of
a theta family over a field `k` over a local ring, and concludes that one function detects all
tangent vectors of the kernel at `o`; here `G`, `O`, the base ring `B` and the elements `b`, `d`
are arbitrary, and the conclusion is the geometric statement before passing to functions, over
any `B`, for any `K` with the universal property of the kernel.
`TauCeti.GroupScheme.IsTangentLine.exists_forall_snd_eq_zero` then passes to functions as in the
source, for an affine kernel over a domain `B`.
-/

public section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open TauCeti.AlgebraicGeometry (dualNumberScale dualNumberScale_comp_homMk_specMap_inlHom_assoc)
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
  {ρ : O →+* End (CommGrp.mk G)} {B : CommRingCat.{u}}

variable (ρ) in
/-- **Tangent lines.** Let `s : Spec B ⟶ S`. The tangent vectors at the unit over `B` are the
points of `G` over `B[ε]` that reduce to the unit over `B`. A homomorphism `L` from `B` to them is
a *tangent line* on which `O` acts through `χ : O → B` and into which `ρ b` maps all tangent
vectors if `L` is injective, compatible with the substitutions `ε ↦ c ε`, satisfies
`ρ a (L c) = L (χ a * c)`, and `ρ b` maps every tangent vector into the image of `L`. -/
structure IsTangentLine (s : Spec B ⟶ S) (χ : O → B) (b : O)
    (L : Multiplicative B →* infinitesimalPoints G
      (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
      (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s)) : Prop where
  /-- `L` is injective. -/
  injective : Function.Injective L
  /-- `O` acts on the image of `L` through `χ`. -/
  comp_asHom (a : O) (c : B) :
    (L (.ofAdd c)).val ≫ (ρ a).asHom.hom.hom.hom = (L (.ofAdd (χ a * c))).val
  /-- The substitution `ε ↦ c ε` multiplies `L` by `c`. -/
  dualNumberScale_comp (c d : B) :
    dualNumberScale s c ≫ (L (.ofAdd d)).val = (L (.ofAdd (c * d))).val
  /-- `ρ b` maps every tangent vector into the image of `L`. -/
  exists_comp_asHom_eq : ∀ v ∈ infinitesimalPoints G
      (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
      (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s),
    ∃ c, v ≫ (ρ b).asHom.hom.hom.hom = (L (.ofAdd c)).val

/-- **Kernels have at most a line of tangent vectors.** Let `L` be a tangent line over
`s : Spec B ⟶ S` on which `O` acts through `χ` and into which `ρ b` maps all tangent vectors, and
let `d` be coprime to `b` (`r * d + c * b = 1`) with `χ d = 0`. Let `j : K ⟶ G` be a monomorphism
killed by `ρ d` through which every point killed by `ρ d` factors, for instance the kernel of
`ρ d`. Then for each point `o` of `K` over `s` there is a point `v₀` of `K` over `Spec B[ε]`
such that every tangent vector `v` at `o` (a point over `Spec B[ε]` reducing to `o`) is obtained
from `v₀` by a substitution `ε ↦ e ε`. -/
theorem IsTangentLine.exists_forall_eq_dualNumberScale_comp {s : Spec B ⟶ S} {χ : O → B} {b : O}
    {L} (hL : IsTangentLine ρ s χ b L) {d c r : O} (hd : χ d = 0) (hrc : r * d + c * b = 1)
    {K : Over S} (j : K ⟶ G) [Mono j] (hj : j ≫ (ρ d).asHom.hom.hom.hom = 1)
    (h_lift : ∀ ⦃T : Over S⦄ (w : T ⟶ G), w ≫ (ρ d).asHom.hom.hom.hom = 1 → ∃ u, u ≫ j = w)
    (o : Over.mk s ⟶ K) :
    ∃ v₀ : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ K,
      ∀ v : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ K,
        Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)) ≫ v.left =
          o.left →
        ∃ e : B, v = dualNumberScale s e ≫ v₀ := by
  let ε := CommRingCat.ofHom (inlHom B B)
  let π := CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)
  -- `p` is the constant tangent vector at `o`, and `v₀` lifts its translate by `L 1`.
  let p : Over.mk (Spec.map ε ≫ s) ⟶ G :=
    Over.homMk (U := Over.mk (Spec.map ε ≫ s)) (V := Over.mk s) (Spec.map ε) ≫ o ≫ j
  have hp : p ≫ (ρ d).asHom.hom.hom.hom = 1 := by
    simp only [p, Category.assoc, hj, MonObj.comp_one]
  obtain ⟨v₀, hv₀⟩ := h_lift ((L (.ofAdd 1)).val * p) (by
    simp [MonObj.mul_comp, hL.comp_asHom, hd, hp])
  refine ⟨v₀, fun v (hv : Spec.map π ≫ v.left = o.left) ↦ ?_⟩
  -- `w = v / p` is a tangent vector killed by `ρ d`, so it is `ρ c (ρ b w)`, in the line.
  have hw_mem : v ≫ j / p ∈ infinitesimalPoints G (Spec.map π) (Spec.map ε ≫ s) := by
    rw [div_mem_infinitesimalPoints_iff]
    ext : 1
    simp only [Over.comp_left, Over.homMk_left, p]
    simp [π, ε, reassoc_of% hv]
  have hw_d : (v ≫ j / p) ≫ (ρ d).asHom.hom.hom.hom = 1 := by
    simp [GrpObj.div_comp, hj, hp]
  obtain ⟨e', he'⟩ := hL.exists_comp_asHom_eq _ hw_mem
  have hw : v ≫ j / p = (L (.ofAdd (χ c * e'))).val := by
    have h := congrArg (fun a ↦ (v ≫ j / p) ≫ (ρ a).asHom.hom.hom.hom) hrc
    simp only [map_add, map_one, End.add_asHom, CommGrp.add_hom_hom_hom, MonObj.comp_mul,
      ρ.comp_mul_asHom, hw_d, he', hL.comp_asHom, MonObj.one_comp, one_mul, End.one_asHom] at h
    simpa using h.symm
  refine ⟨χ c * e', (cancel_mono j).mp ?_⟩
  have hqp : dualNumberScale s (χ c * e') ≫ p = p :=
    dualNumberScale_comp_homMk_specMap_inlHom_assoc s _ (o ≫ j)
  simp only [Category.assoc, hv₀, MonObj.comp_mul, hL.dualNumberScale_comp, hqp, mul_one, ← hw,
    div_mul_cancel]

/-- **A function detecting tangent vectors of a kernel.** Let `L` be a tangent line over
`s : Spec B ⟶ S`, `B` a domain, on which `O` acts through `χ` and into which `ρ b` maps all tangent
vectors, and let `d` be coprime to `b` with `χ d = 0`. Let `j : Spec A ⟶ G` over `S` be a
monomorphism killed by `ρ d` through which every point killed by `ρ d` factors. Then for each
point `o : A ⟶ B` over `s` some `T ∈ A` has the following property: a ring map `ψ : A ⟶ B[ε]` over
`S` reducing to `o` with `(ψ T).snd = 0` has `(ψ a).snd = 0` for all `a`. -/
theorem IsTangentLine.exists_forall_snd_eq_zero [IsDomain B] {s : Spec B ⟶ S} {χ : O → B}
    {b : O} {L} (hL : IsTangentLine ρ s χ b L) {d c r : O} (hd : χ d = 0)
    (hrc : r * d + c * b = 1) {A : CommRingCat.{u}} {q : Spec A ⟶ S} (j : Over.mk q ⟶ G) [Mono j]
    (hj : j ≫ (ρ d).asHom.hom.hom.hom = 1)
    (h_lift : ∀ ⦃T : Over S⦄ (w : T ⟶ G), w ≫ (ρ d).asHom.hom.hom.hom = 1 → ∃ u, u ≫ j = w)
    (o : A ⟶ B) (ho : Spec.map o ≫ q = s) :
    ∃ T : A, ∀ ψ : A ⟶ CommRingCat.of (TrivSqZeroExt B B),
      Spec.map ψ ≫ q = Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s →
      (∀ a : A, (ψ a).fst = o a) → (ψ T).snd = 0 → ∀ a : A, (ψ a).snd = 0 := by
  obtain ⟨v₀, hv₀⟩ :=
    hL.exists_forall_eq_dualNumberScale_comp hd hrc j hj h_lift (Over.homMk (Spec.map o) ho)
  set ψ₀ := Spec.preimage v₀.left
  -- `T` is any function with nonzero derivative along `v₀`, if there is one.
  obtain ⟨T, hT⟩ : ∃ T : A, (ψ₀ T).snd = 0 → ∀ a : A, (ψ₀ a).snd = 0 :=
    forall_imp_iff_exists_imp.mp id
  refine ⟨T, fun ψ hψ hfst hψT a ↦ ?_⟩
  obtain ⟨e, he⟩ := hv₀ (Over.homMk (Spec.map ψ) hψ) (by
    change Spec.map _ ≫ Spec.map ψ = Spec.map o
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact hfst x)
  -- Every tangent vector at `o` is the substitution `ε ↦ e ε` applied to `v₀`.
  have hψ_eq : ψ = ψ₀ ≫ CommRingCat.ofHom
      (TrivSqZeroExt.map (e • LinearMap.id : B →ₗ[B] B) :
        TrivSqZeroExt B B →+* TrivSqZeroExt B B) := by
    apply Spec.map_injective
    have := congrArg (·.left) he
    simpa [ψ₀] using this
  have h_snd (x : A) : (ψ x).snd = e * (ψ₀ x).snd := by
    rw [hψ_eq]
    simp
  rw [h_snd] at hψT ⊢
  rcases mul_eq_zero.mp hψT with h | h
  · simp [h]
  · simp [hT h a]

end TauCeti.GroupScheme
