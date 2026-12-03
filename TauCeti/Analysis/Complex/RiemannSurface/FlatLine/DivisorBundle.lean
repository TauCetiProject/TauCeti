/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FlatLine
public import TauCeti.Analysis.Polynomial.SymmetricPower
public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# The divisor bundle of a flat line over a complex torus

Let `L ⊆ ℂ` be a lattice and `ψ : L → S¹` a unitary character, and let `N = TauCeti.FlatLine ψ`
be the flat line of holonomy `ψ` over the torus `ℂ / L`: the orbit space of `ℂ × ℂ` under
`ω +ᵥ (z, v) = (z + ω, ψ ω v)`. Its power `Nʲ` is the flat line of the character `ψ ^ j`.

This file constructs two spaces over the torus and identifies them.

**Fibrewise divisors.** The *relative symmetric power* `TauCeti.FlatLineSym ψ m` is the space of
effective divisors of degree `m` in the fibres of `N`: the orbit space of `ℂ × Sym ℂ m` under
`ω +ᵥ (z, D) = (z + ω, ψ ω • D)`, where `ψ ω • D` multiplies every point of the unordered tuple
`D` by `ψ ω`. A point `[(z, D)]` is the divisor of the fibre of `N` over `[z]` whose points have
fibre coordinates `D`. This is the space in which a degree-`m` vortex in the fibres of `N`
records its zeros.

**The divisor bundle.** The *divisor bundle* `TauCeti.DivisorBundle ψ m` is
`N ⊕ N² ⊕ ⋯ ⊕ Nᵐ`: the orbit space of `ℂ × (Fin m → ℂ)` under
`ω +ᵥ (z, c) = (z + ω, (ψ ω ^ (j + 1) c j)_j)`, whose `j`-th coordinate is a point of
`N^(j + 1)`. It is a complex manifold of dimension `m + 1`, like `N` itself
(`TauCeti.instIsManifoldAddQuotient`); its projection to the torus
(`TauCeti.DivisorBundle.proj`) and its components `DivisorBundle ψ m → FlatLine (ψ ^ (j + 1))`
(`TauCeti.DivisorBundle.component`) are holomorphic, and a point is determined by its base point
and its components (`TauCeti.DivisorBundle.ext_iff`), any compatible family of which occurs
(`TauCeti.DivisorBundle.exists_proj_eq_and_forall_component_eq`). So, as a set, it is the fibre
product over the torus of the flat lines `N^(j + 1)`, `j < m`.

**Coefficients of divisors.** Multiplying the points of `D` by `a` multiplies its `k`-th
elementary symmetric function `e_k(D)` by `aᵏ`, so `[(z, D)] ↦ [(z, (e_(j + 1)(D))_j)]` is well
defined, and its inverse takes the unordered tuple with prescribed elementary symmetric functions
(`Sym.ofEsymm`), which depends continuously on them because the roots of a monic polynomial depend
continuously on its coefficients. This gives a homeomorphism over the torus
(`TauCeti.FlatLineSym.divisorBundleHomeomorph`, `TauCeti.FlatLineSym.proj_divisorBundleHomeomorph`)

`FlatLineSym ψ m ≃ₜ DivisorBundle ψ m`,

under which the `(j + 1)`-th elementary symmetric function of a fibre divisor is its component in
`N^(j + 1)` (`TauCeti.FlatLineSym.divisorBundleHomeomorph_mk`), and the zero section of `N` taken
with multiplicity `m` is the zero section of the divisor bundle
(`TauCeti.FlatLineSym.divisorBundleHomeomorph_mk_replicate_zero`). Collisions of points are
included: the divisor bundle is a manifold also along the divisors with repeated points, where the
relative symmetric power has no evident chart.

This is the model of the space of fibrewise divisors in the normal bundle of a square-zero torus
in Taubes's construction of Seiberg–Witten solutions from a torus taken with multiplicity `m`: the
zeros of the vortices in the fibres of the normal line form a section of the relative symmetric
power, that is, of the divisor bundle, and the deformations of such a section are governed by the
Cauchy–Riemann operators `∂bar + j c` of the flat lines `Nʲ` (`TauCeti.torusDivisorOperator`).

## Main definitions

* `TauCeti.DivisorBundle ψ m`: the divisor bundle `N ⊕ N² ⊕ ⋯ ⊕ Nᵐ` of the flat line.
* `TauCeti.DivisorBundle.proj`, `TauCeti.DivisorBundle.component`: its projection to the torus and
  its components in the flat lines `N^(j + 1)`.
* `TauCeti.FlatLineSym ψ m`: the relative `m`-th symmetric power of the flat line, the fibrewise
  effective divisors of degree `m`.
* `TauCeti.FlatLineSym.divisorBundleHomeomorph`: the homeomorphism `FlatLineSym ψ m ≃ₜ
  DivisorBundle ψ m` given by the elementary symmetric functions of the fibre divisors.

## Main results

* `TauCeti.DivisorBundle.contMDiff_proj`, `TauCeti.DivisorBundle.contMDiff_component`: the
  projection and the components are holomorphic.
* `TauCeti.DivisorBundle.ext_iff`,
  `TauCeti.DivisorBundle.exists_proj_eq_and_forall_component_eq`: a point of the divisor bundle is
  determined by, and can be built from, a compatible family of components, so as a set it is the
  fibre product of the lines `N^(j + 1)` over the torus.
* `TauCeti.FlatLineSym.proj_divisorBundleHomeomorph`,
  `TauCeti.FlatLineSym.divisorBundleHomeomorph_mk`: the homeomorphism lies over the torus and its
  components are the elementary symmetric functions.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. **52** (1999),
  453–609.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 2 (flat line bundles
  on complex tori).
-/

public section

noncomputable section

open Function Set Topology
open scoped Manifold

namespace TauCeti

variable {L : Submodule ℤ ℂ} (ψ : AddChar L Circle) (m : ℕ)

/-! ### The divisor bundle -/

/-- The lattice `L`, acting on `ℂ × (Fin m → ℂ)` through the powers of the unitary character `ψ`
by `ω +ᵥ (z, c) = (z + ω, (ψ ω ^ (j + 1) c j)_j)`. The orbit space of this action is the divisor
bundle `N ⊕ N² ⊕ ⋯ ⊕ Nᵐ` of the flat line `N` of holonomy `ψ` (`TauCeti.DivisorBundle`). -/
def DivisorBundleLattice (_ψ : AddChar L Circle) (_m : ℕ) : Type := L

namespace DivisorBundleLattice

instance : AddCommGroup (DivisorBundleLattice ψ m) := inferInstanceAs (AddCommGroup L)

/-- The lattice vector underlying an element of `DivisorBundleLattice ψ m`. -/
def toLattice : DivisorBundleLattice ψ m ≃+ L := AddEquiv.refl _

instance : AddAction (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ)) where
  vadd ω p := (p.1 + (toLattice ψ m ω : ℂ),
    fun j : Fin m ↦ (ψ (toLattice ψ m ω) : ℂ) ^ ((j : ℕ) + 1) * p.2 j)
  zero_vadd p := by
    -- Unfold the action field to expose the translation and the multipliers.
    change (p.1 + ((toLattice ψ m 0 : L) : ℂ),
      fun j : Fin m ↦ (ψ (toLattice ψ m 0) : ℂ) ^ ((j : ℕ) + 1) * p.2 j) = p
    simp
  add_vadd ω ω' p := by
    -- Unfold the action field to expose the translation and the multipliers.
    change (p.1 + ((toLattice ψ m (ω + ω') : L) : ℂ),
        fun j : Fin m ↦ (ψ (toLattice ψ m (ω + ω')) : ℂ) ^ ((j : ℕ) + 1) * p.2 j) =
      (p.1 + (toLattice ψ m ω' : ℂ) + (toLattice ψ m ω : ℂ), fun j : Fin m ↦
        (ψ (toLattice ψ m ω) : ℂ) ^ ((j : ℕ) + 1) *
          ((ψ (toLattice ψ m ω') : ℂ) ^ ((j : ℕ) + 1) * p.2 j))
    simp only [map_add, Submodule.coe_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_pow]
    exact Prod.ext (by ring) (funext fun _ ↦ by ring)

/-- The lattice vector `ω` acts by `(z, c) ↦ (z + ω, (ψ ω ^ (j + 1) c j)_j)`. -/
@[simp]
theorem vadd_def (ω : DivisorBundleLattice ψ m) (p : ℂ × (Fin m → ℂ)) :
    ω +ᵥ p = (p.1 + (toLattice ψ m ω : ℂ),
      fun j : Fin m ↦ (ψ (toLattice ψ m ω) : ℂ) ^ ((j : ℕ) + 1) * p.2 j) :=
  (rfl)

/-- The action is free: already its first coordinate, a translation by `ω`, determines `ω`. -/
instance : IsCancelVAdd (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ)) :=
  isCancelVAdd_iff_eq_zero_of_vadd_eq.2 fun ω p h ↦ (toLattice ψ m).injective <| by
    simpa [Prod.ext_iff] using congrArg Prod.fst h

instance : ContinuousConstVAdd (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ)) :=
  ⟨fun ω ↦ by
    simp only [vadd_def]
    fun_prop⟩

instance (n : WithTop ℕ∞) :
    ContMDiffConstVAdd 𝓘(ℂ, ℂ × (Fin m → ℂ)) n (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ)) :=
  ⟨fun ω ↦ by
    rw [contMDiff_iff_contDiff]
    simp only [vadd_def]
    exact (contDiff_fst.add contDiff_const).prodMk
      (contDiff_pi.2 fun j ↦ contDiff_const.mul (contDiff_pi.1 contDiff_snd j))⟩

/-- The action is also real smooth, so the divisor bundle is a real manifold with the orbit
projection a real local diffeomorphism. -/
instance (n : WithTop ℕ∞) :
    ContMDiffConstVAdd 𝓘(ℝ, ℂ × (Fin m → ℂ)) n (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ)) :=
  ⟨fun ω ↦ by
    rw [contMDiff_iff_contDiff]
    simp only [vadd_def]
    exact (contDiff_fst.add contDiff_const).prodMk
      (contDiff_pi.2 fun j ↦ contDiff_const.mul (contDiff_pi.1 contDiff_snd j))⟩

/-- The action is properly discontinuous because its first coordinate is the translation action
of the discrete lattice `L` on `ℂ`. -/
instance [DiscreteTopology L] :
    ProperlyDiscontinuousVAdd (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ)) := by
  refine ⟨fun {K₁ K₂} hK₁ hK₂ ↦ ?_⟩
  refine ((ProperlyDiscontinuousVAdd.finite_disjoint_inter_image (Γ := L)
    (hK₁.image continuous_fst) (hK₂.image continuous_fst)).preimage
    (toLattice ψ m).injective.injOn).subset ?_
  rintro ω hω
  obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hω
  refine ⟨p.1 + (toLattice ψ m ω : ℂ), ⟨p.1, mem_image_of_mem _ hp, ?_⟩, ⟨_, hq, rfl⟩⟩
  simp [Submodule.vadd_def, add_comm]

end DivisorBundleLattice

/-- The **divisor bundle** `N ⊕ N² ⊕ ⋯ ⊕ Nᵐ` of the flat line `N` of holonomy `ψ` over the
complex torus `ℂ / L`: the orbit space of `ℂ × (Fin m → ℂ)` under
`ω +ᵥ (z, c) = (z + ω, (ψ ω ^ (j + 1) c j)_j)`, whose `j`-th coordinate is a point of the flat line
`N^(j + 1)` of holonomy `ψ ^ (j + 1)`. For a full lattice `L` it is a complex manifold of
dimension `m + 1`, and the orbit projection is a local biholomorphism
(`TauCeti.instIsManifoldAddQuotient`, `TauCeti.isLocalDiffeomorph_addQuotientMk`). It is the
space of fibrewise effective divisors of degree `m` of `N`, through their elementary symmetric
functions (`TauCeti.FlatLineSym.divisorBundleHomeomorph`). -/
abbrev DivisorBundle := AddAction.orbitRel.Quotient (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ))

namespace DivisorBundle

variable {ψ m}

/-- Two points `p` and `q` of `ℂ × (Fin m → ℂ)` represent the same point of the divisor bundle
exactly when `p = (q.1 + ω, (ψ ω ^ (j + 1) q.2 j)_j)` for a lattice vector `ω`. -/
theorem mk_eq_mk_iff {p q : ℂ × (Fin m → ℂ)} :
    (Quotient.mk _ p : DivisorBundle ψ m) = Quotient.mk _ q ↔
      ∃ ω : L, p.1 = q.1 + ω ∧ ∀ j : Fin m, p.2 j = (ψ ω : ℂ) ^ ((j : ℕ) + 1) * q.2 j := by
  rw [Quotient.eq]
  refine ⟨fun ⟨ω, h⟩ ↦ ⟨DivisorBundleLattice.toLattice ψ m ω, ?_⟩, fun ⟨ω, h₁, h₂⟩ ↦
    ⟨(DivisorBundleLattice.toLattice ψ m).symm ω, ?_⟩⟩
  · subst h
    exact ⟨rfl, fun _ ↦ rfl⟩
  · exact Prod.ext h₁.symm (funext fun j ↦ (h₂ j).symm)

/-- The point `(z + ω, (ψ ω ^ (j + 1) c j)_j)` represents the same point of the divisor bundle as
`(z, c)`. -/
theorem mk_add_mul (z : ℂ) (c : Fin m → ℂ) (ω : L) :
    (Quotient.mk _ (z + ω, fun j : Fin m ↦ (ψ ω : ℂ) ^ ((j : ℕ) + 1) * c j) : DivisorBundle ψ m) =
      Quotient.mk _ (z, c) :=
  mk_eq_mk_iff.2 ⟨ω, rfl, fun _ ↦ rfl⟩

/-- The projection of the divisor bundle to the torus, induced by `(z, c) ↦ z`. -/
def proj : DivisorBundle ψ m → AddAction.orbitRel.Quotient L ℂ :=
  AddActionHom.orbitRelQuotientMap
    (⟨Prod.fst, fun _ _ ↦ add_comm _ _⟩ :
      ℂ × (Fin m → ℂ) →ₑ[DivisorBundleLattice.toLattice ψ m] ℂ)

@[simp]
theorem proj_mk (p : ℂ × (Fin m → ℂ)) :
    proj (Quotient.mk _ p : DivisorBundle ψ m) = Quotient.mk (AddAction.orbitRel L ℂ) p.1 :=
  AddActionHom.orbitRelQuotientMap_mk _ p

/-- The `j`-th component of the divisor bundle, with values in the flat line `N^(j + 1)` of
holonomy `ψ ^ (j + 1)`, induced by `(z, c) ↦ (z, c j)`. -/
def component (j : Fin m) : DivisorBundle ψ m → FlatLine (ψ ^ ((j : ℕ) + 1)) :=
  AddActionHom.orbitRelQuotientMap
    (⟨fun p ↦ (p.1, p.2 j), fun ω p ↦ by simp [pow_apply, Circle.coe_pow]⟩ :
      ℂ × (Fin m → ℂ) →ₑ[(FlatLineLattice.toLattice (ψ ^ ((j : ℕ) + 1))).symm ∘
        DivisorBundleLattice.toLattice ψ m] ℂ × ℂ)

@[simp]
theorem component_mk (j : Fin m) (p : ℂ × (Fin m → ℂ)) :
    component j (Quotient.mk _ p : DivisorBundle ψ m) = Quotient.mk _ (p.1, p.2 j) :=
  AddActionHom.orbitRelQuotientMap_mk _ p

/-- The components of the divisor bundle lie over the same point of the torus. -/
@[simp]
theorem proj_component (j : Fin m) (x : DivisorBundle ψ m) :
    FlatLine.proj (component j x) = proj x := by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
  simp

/-- **A point of the divisor bundle is determined by its base point and its components.** For
`m ≥ 1` the components alone determine it; the base point is needed only for `m = 0`, where the
divisor bundle is the torus. -/
theorem ext {x y : DivisorBundle ψ m} (h₀ : proj x = proj y)
    (h : ∀ j, component j x = component j y) : x = y := by
  obtain ⟨⟨z, c⟩, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨⟨z', c'⟩, rfl⟩ := Quotient.mk_surjective y
  simp only [proj_mk, component_mk] at h₀ h
  have hω := L.orbitRelQuotient_mk_eq_mk_iff.1 h₀
  refine mk_eq_mk_iff.2 ⟨⟨z - z', hω⟩, by simp, fun j ↦ ?_⟩
  obtain ⟨ω', h₁, h₂⟩ := FlatLine.mk_eq_mk_iff.1 (h j)
  -- The lattice vectors of the base and of the component agree, since both translate `z'` to `z`.
  have hωω' : ω' = ⟨z - z', hω⟩ := Subtype.ext (by simp only at h₁ ⊢; linear_combination -h₁)
  subst hωω'
  simpa [pow_apply] using h₂

/-- Two points of the divisor bundle are equal exactly when their base points and all their
components are. -/
theorem ext_iff {x y : DivisorBundle ψ m} :
    x = y ↔ proj x = proj y ∧ ∀ j, component j x = component j y :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, fun h ↦ ext h.1 h.2⟩

/-- **Every compatible family of components occurs.** Given a point `b` of the torus and points
`n j` of the flat lines `N^(j + 1)` over `b`, there is a point of the divisor bundle over `b` with
components `n j`. With `TauCeti.DivisorBundle.ext`, the map sending a point to its base point and
its components is a bijection onto the compatible families. -/
theorem exists_proj_eq_and_forall_component_eq (b : AddAction.orbitRel.Quotient L ℂ)
    (n : ∀ j : Fin m, FlatLine (ψ ^ ((j : ℕ) + 1))) (hn : ∀ j, FlatLine.proj (n j) = b) :
    ∃ x : DivisorBundle ψ m, proj x = b ∧ ∀ j, component j x = n j := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  choose v hv using fun j ↦ FlatLine.exists_eq_mk_of_proj_eq (hn j)
  exact ⟨Quotient.mk _ (z, v), proj_mk _, fun j ↦ (component_mk j _).trans (hv j).symm⟩

variable [DiscreteTopology L]

/-- The projection of the divisor bundle to the torus is holomorphic. -/
theorem contMDiff_proj (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ) n (proj (ψ := ψ) (m := m)) := by
  refine ((isLocalDiffeomorph_addQuotientMk (G := DivisorBundleLattice ψ m)
    (M := ℂ × (Fin m → ℂ)) (I := 𝓘(ℂ, ℂ × (Fin m → ℂ))) (n := ⊤)).contMDiff_comp_iff
    Quotient.mk_surjective le_top).1 ?_
  have h : proj ∘ (Quotient.mk (AddAction.orbitRel (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ))))
      = Quotient.mk (AddAction.orbitRel L ℂ) ∘ Prod.fst := funext proj_mk
  rw [h]
  exact ((isLocalDiffeomorph_addQuotientMk (G := L) (M := ℂ) (I := 𝓘(ℂ)) (n := ⊤)).contMDiff.of_le
    le_top).comp (contMDiff_iff_contDiff.2 contDiff_fst)

/-- The components of the divisor bundle are holomorphic. -/
theorem contMDiff_component (n : WithTop ℕ∞) (j : Fin m) :
    ContMDiff 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, ℂ × ℂ) n (component (ψ := ψ) j) := by
  refine ((isLocalDiffeomorph_addQuotientMk (G := DivisorBundleLattice ψ m)
    (M := ℂ × (Fin m → ℂ)) (I := 𝓘(ℂ, ℂ × (Fin m → ℂ))) (n := ⊤)).contMDiff_comp_iff
    Quotient.mk_surjective le_top).1 ?_
  have h : component j ∘
      (Quotient.mk (AddAction.orbitRel (DivisorBundleLattice ψ m) (ℂ × (Fin m → ℂ)))) =
      Quotient.mk (AddAction.orbitRel (FlatLineLattice (ψ ^ ((j : ℕ) + 1))) (ℂ × ℂ)) ∘
        fun p ↦ (p.1, p.2 j) := funext (component_mk j)
  rw [h]
  exact ((isLocalDiffeomorph_addQuotientMk (G := FlatLineLattice (ψ ^ ((j : ℕ) + 1)))
    (M := ℂ × ℂ) (I := 𝓘(ℂ, ℂ × ℂ)) (n := ⊤)).contMDiff.of_le le_top).comp
    (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_pi.1 contDiff_snd j)))

end DivisorBundle

/-! ### Fibrewise divisors -/

/-- The lattice `L`, acting on `ℂ × Sym ℂ m` through the unitary character `ψ` by
`ω +ᵥ (z, D) = (z + ω, ψ ω • D)`, where `ψ ω • D` multiplies every point of `D` by `ψ ω`. The
orbit space of this action is the space of fibrewise divisors of degree `m` of the flat line of
holonomy `ψ` (`TauCeti.FlatLineSym`). -/
def FlatLineSymLattice (_ψ : AddChar L Circle) (_m : ℕ) : Type := L

namespace FlatLineSymLattice

instance : AddCommGroup (FlatLineSymLattice ψ m) := inferInstanceAs (AddCommGroup L)

/-- The lattice vector underlying an element of `FlatLineSymLattice ψ m`. -/
def toLattice : FlatLineSymLattice ψ m ≃+ L := AddEquiv.refl _

instance : AddAction (FlatLineSymLattice ψ m) (ℂ × Sym ℂ m) where
  vadd ω p := (p.1 + (toLattice ψ m ω : ℂ), p.2.map ((ψ (toLattice ψ m ω) : ℂ) * ·))
  zero_vadd p := by
    -- Unfold the action field to expose the translation and the multiplier.
    change (p.1 + ((toLattice ψ m 0 : L) : ℂ), p.2.map ((ψ (toLattice ψ m 0) : ℂ) * ·)) = p
    simp
  add_vadd ω ω' p := by
    -- Unfold the action field to expose the translation and the multiplier.
    change (p.1 + ((toLattice ψ m (ω + ω') : L) : ℂ),
        p.2.map ((ψ (toLattice ψ m (ω + ω')) : ℂ) * ·)) =
      (p.1 + (toLattice ψ m ω' : ℂ) + (toLattice ψ m ω : ℂ),
        (p.2.map ((ψ (toLattice ψ m ω') : ℂ) * ·)).map ((ψ (toLattice ψ m ω) : ℂ) * ·))
    simp only [map_add, Submodule.coe_add, AddChar.map_add_eq_mul, Circle.coe_mul, Sym.map_map]
    exact Prod.ext (by ring) (congrArg (Sym.map · p.2) (funext fun _ ↦ by simp [mul_assoc]))

/-- The lattice vector `ω` acts by `(z, D) ↦ (z + ω, ψ ω • D)`. -/
@[simp]
theorem vadd_def (ω : FlatLineSymLattice ψ m) (p : ℂ × Sym ℂ m) :
    ω +ᵥ p = (p.1 + (toLattice ψ m ω : ℂ), p.2.map ((ψ (toLattice ψ m ω) : ℂ) * ·)) :=
  (rfl)

end FlatLineSymLattice

/-- The **relative `m`-th symmetric power** of the flat line `N` of holonomy `ψ` over the torus
`ℂ / L`: the space of effective divisors of degree `m` in the fibres of `N`, the orbit space of
`ℂ × Sym ℂ m` under `ω +ᵥ (z, D) = (z + ω, ψ ω • D)`. The point `[(z, D)]` is the divisor of the
fibre of `N` over `[z]` whose points have fibre coordinates `D` over `z`, repeated points
included. -/
abbrev FlatLineSym := AddAction.orbitRel.Quotient (FlatLineSymLattice ψ m) (ℂ × Sym ℂ m)

namespace FlatLineSym

variable {ψ m}

/-- Two points `p` and `q` of `ℂ × Sym ℂ m` represent the same fibre divisor exactly when
`p = (q.1 + ω, ψ ω • q.2)` for a lattice vector `ω`. -/
theorem mk_eq_mk_iff {p q : ℂ × Sym ℂ m} :
    (Quotient.mk _ p : FlatLineSym ψ m) = Quotient.mk _ q ↔
      ∃ ω : L, p.1 = q.1 + ω ∧ p.2 = q.2.map ((ψ ω : ℂ) * ·) := by
  rw [Quotient.eq]
  refine ⟨fun ⟨ω, h⟩ ↦ ⟨FlatLineSymLattice.toLattice ψ m ω, ?_⟩, fun ⟨ω, h⟩ ↦
    ⟨(FlatLineSymLattice.toLattice ψ m).symm ω, ?_⟩⟩
  · simpa [Prod.ext_iff, eq_comm] using h
  · simpa [Prod.ext_iff, eq_comm] using h

/-- The fibre divisor with points `ψ ω • D` over `z + ω` is the fibre divisor with points `D` over
`z`. -/
theorem mk_add_map (z : ℂ) (D : Sym ℂ m) (ω : L) :
    (Quotient.mk _ (z + ω, D.map ((ψ ω : ℂ) * ·)) : FlatLineSym ψ m) = Quotient.mk _ (z, D) :=
  mk_eq_mk_iff.2 ⟨ω, rfl, rfl⟩

/-- The projection of the fibrewise divisors to the torus, induced by `(z, D) ↦ z`. -/
def proj : FlatLineSym ψ m → AddAction.orbitRel.Quotient L ℂ :=
  AddActionHom.orbitRelQuotientMap
    (⟨Prod.fst, fun _ _ ↦ add_comm _ _⟩ : ℂ × Sym ℂ m →ₑ[FlatLineSymLattice.toLattice ψ m] ℂ)

@[simp]
theorem proj_mk (p : ℂ × Sym ℂ m) :
    proj (Quotient.mk _ p : FlatLineSym ψ m) = Quotient.mk (AddAction.orbitRel L ℂ) p.1 :=
  AddActionHom.orbitRelQuotientMap_mk _ p

/-! ### Coefficients of fibrewise divisors -/

/-- The elementary symmetric functions of the fibre coordinates,
`(z, D) ↦ (z, (e_(j + 1)(D))_j)`, equivariant for the lattice actions. -/
private def esymmCoord :
    ℂ × Sym ℂ m →ₑ[(DivisorBundleLattice.toLattice ψ m).symm ∘ FlatLineSymLattice.toLattice ψ m]
      ℂ × (Fin m → ℂ) where
  toFun p := (p.1, fun j : Fin m ↦ (p.2 : Multiset ℂ).esymm ((j : ℕ) + 1))
  map_vadd' ω p := by
    refine Prod.ext (by simp) (funext fun j ↦ ?_)
    simp only [FlatLineSymLattice.vadd_def, DivisorBundleLattice.vadd_def, comp_apply,
      AddEquiv.apply_symm_apply, Sym.coe_map]
    -- Multiplying the points by `a` multiplies `e_k` by `aᵏ`.
    rw [← smul_eq_mul, Multiset.pow_smul_esymm]
    simp only [smul_eq_mul]

/-- The fibre divisor with prescribed elementary symmetric functions, `(z, d) ↦ (z, ofEsymm d)`,
equivariant for the lattice actions. -/
private def ofEsymmCoord :
    ℂ × (Fin m → ℂ) →ₑ[(FlatLineSymLattice.toLattice ψ m).symm ∘ DivisorBundleLattice.toLattice ψ m]
      ℂ × Sym ℂ m where
  toFun p := (p.1, Sym.ofEsymm p.2)
  map_vadd' ω p := by
    refine Prod.ext (by simp) (Sym.eq_ofEsymm_iff.2 fun j ↦ ?_).symm
    simp only [FlatLineSymLattice.vadd_def, DivisorBundleLattice.vadd_def, comp_apply,
      AddEquiv.apply_symm_apply, Sym.coe_map]
    -- Multiplying the points by `a` multiplies `e_k` by `aᵏ`.
    rw [← Sym.esymm_ofEsymm p.2 j, ← smul_eq_mul, Multiset.pow_smul_esymm]
    simp only [smul_eq_mul]

/-- **Fibrewise divisors are points of the divisor bundle.** The homeomorphism
`[(z, D)] ↦ [(z, (e_(j + 1)(D))_j)]` from the effective divisors of degree `m` in the fibres of the
flat line `N` to the divisor bundle `N ⊕ N² ⊕ ⋯ ⊕ Nᵐ`, over the torus: the `(j + 1)`-th elementary
symmetric function of a fibre divisor is a point of `N^(j + 1)`. Its inverse sends
`[(z, d)]` to the divisor whose points are the roots of `Xᵐ - d₀ Xᵐ⁻¹ + d₁ Xᵐ⁻² - ⋯`, repeated
roots included. -/
def divisorBundleHomeomorph : FlatLineSym ψ m ≃ₜ DivisorBundle ψ m where
  toFun := AddActionHom.orbitRelQuotientMap esymmCoord
  invFun := AddActionHom.orbitRelQuotientMap ofEsymmCoord
  left_inv x := by
    obtain ⟨⟨z, D⟩, rfl⟩ := Quotient.mk_surjective x
    rw [AddActionHom.orbitRelQuotientMap_mk, AddActionHom.orbitRelQuotientMap_mk]
    exact congrArg (Quotient.mk _) (Prod.ext rfl (Sym.ofEsymm_esymm D))
  right_inv x := by
    obtain ⟨⟨z, d⟩, rfl⟩ := Quotient.mk_surjective x
    rw [AddActionHom.orbitRelQuotientMap_mk, AddActionHom.orbitRelQuotientMap_mk]
    exact congrArg (Quotient.mk _) (Prod.ext rfl (funext (Sym.esymm_ofEsymm d)))
  continuous_toFun := by
    have h : Continuous (esymmCoord (ψ := ψ) (m := m)) :=
      continuous_fst.prodMk (continuous_pi fun j ↦ (Sym.continuous_esymm _).comp continuous_snd)
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact (continuous_quot_mk.comp h).congr fun p ↦ (AddActionHom.orbitRelQuotientMap_mk _ p).symm
  continuous_invFun := by
    have h : Continuous (ofEsymmCoord (ψ := ψ) (m := m)) :=
      continuous_fst.prodMk (Sym.continuous_ofEsymm.comp continuous_snd)
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact (continuous_quot_mk.comp h).congr fun p ↦ (AddActionHom.orbitRelQuotientMap_mk _ p).symm

@[simp]
theorem divisorBundleHomeomorph_mk (z : ℂ) (D : Sym ℂ m) :
    divisorBundleHomeomorph (Quotient.mk _ (z, D) : FlatLineSym ψ m) =
      Quotient.mk _ (z, fun j : Fin m ↦ (D : Multiset ℂ).esymm ((j : ℕ) + 1)) :=
  AddActionHom.orbitRelQuotientMap_mk _ _

@[simp]
theorem divisorBundleHomeomorph_symm_mk (z : ℂ) (d : Fin m → ℂ) :
    (divisorBundleHomeomorph (ψ := ψ)).symm (Quotient.mk _ (z, d)) =
      Quotient.mk _ (z, Sym.ofEsymm d) :=
  AddActionHom.orbitRelQuotientMap_mk _ _

/-- The homeomorphism of fibrewise divisors with the divisor bundle lies over the torus. -/
@[simp]
theorem proj_divisorBundleHomeomorph (x : FlatLineSym ψ m) :
    DivisorBundle.proj (divisorBundleHomeomorph x) = proj x := by
  obtain ⟨⟨z, D⟩, rfl⟩ := Quotient.mk_surjective x
  simp

/-- The zero section of the flat line taken with multiplicity `m` is the zero section of the
divisor bundle. -/
theorem divisorBundleHomeomorph_mk_replicate_zero (z : ℂ) :
    divisorBundleHomeomorph (Quotient.mk _ (z, Sym.replicate m 0) : FlatLineSym ψ m) =
      Quotient.mk _ (z, 0) := by
  rw [divisorBundleHomeomorph_mk]
  congr 2
  funext j
  rw [Sym.coe_replicate, Multiset.esymm_replicate_zero, Pi.zero_apply]

end FlatLineSym

end TauCeti
