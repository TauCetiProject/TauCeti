/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.OfUngraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.OfUngraded
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic

/-!
# Integer lifts of the gradings of type `A` modules, their morphisms and homotopies

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by a nonabelian group `G` with
a distinguished central element `λ`, and their type `A` modules by `G`-sets `S`
(`TauCeti.UngradedAInfinityRightModule.IsGraded`, with `l = λ⁻¹` the degree of the
differentials). An **integer lift** of such a grading is a homomorphism `φ : G → ℤ` with
`φ(l) = 1`, together with a map `ψ : S → ℤ` compatible with the action, `ψ(g · s) = ψ(s) - φ(g)`.
It turns the gradings into `ℤ`-gradings: the degree-`k` piece of the algebra is the sum of the
pieces `Ag g` with `φ(g) = k`, and that of the module is the sum of the pieces `Mg s` with
`ψ(s) = k` (`TauCeti.coarsenGrading`).

An integer lift need not exist, and the results below take one as an argument. In the grading group
`G(Z)` of a pointed matched circle, `g h = h g λ^{2 ([g] ∩ [h])}` (Lipshitz, Ozsváth and Thurston,
(3.42)). When the intersection form is nonzero, as in genus one, a nonzero power of `λ` is therefore
a commutator, so every homomorphism `G(Z) → ℤ` sends `λ` to `0` and `G(Z)` itself has no integer
lift.

The bordered gradings are homological: the differentials have degree `l = λ⁻¹`, and the operation
`m_{n+1}` has degree `λ^{n-1}`. Since `φ(λ) = -1`, the lifted degrees are cohomological: `m_{n+1}`
has lifted degree `1 - n`, and the lifted module degree of an element is minus its Maslov degree
read off `λ`. So a graded type `A` module is integer graded, in the sense of the `ℤ`-graded
`A∞` modules of `TauCeti.Algebra.Homology.AInfinity.Module.Right.OfUngraded`, by the lifted
gradings (`TauCeti.UngradedAInfinityRightModule.IsGraded.isIntGraded_coarsenGrading`).

Over a ring of characteristic two, when the grading of a nonunital DG algebra structure on the
algebra is contained in the lifted grading of the algebra (for instance equal to it) and the
grading of the module is an internal direct sum, the module therefore
becomes a `ℤ`-graded right `A∞` module of the general theory
(`TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule`), with the same operations
and with the lifted grading. This is its `ℤ`-cochain specialization.

The same lift applies to morphisms. A morphism of graded type `A` modules homogeneous of degree `c`
(`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous`) has component `f_{n+1}` of degree
`c λ^n`, whose lift is `φ(c) - n`. When `φ(c) = 0`, as for the homomorphisms of graded modules,
which have degree `c = 1`, the morphism is integer graded
(`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.isIntGraded_coarsenGrading`), and so it is
a morphism between the `ℤ`-cochain specializations of the two modules, with the same components
(`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.toAInfinityRightModuleHom`). Likewise a
homotopy homogeneous for such a degree, whose component `h_{n+1}` has degree `l⁻¹ c λ^n` lifting to
`-n - 1`, is a homotopy between the specializations of the two morphisms
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous.toGradedHomotopy`).

## Main definitions

* `TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule`: in characteristic two,
  a graded type `A` module with an integer lift of its grading, as a `ℤ`-graded right `A∞`
  module.
* `TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.toAInfinityRightModuleHom`: in
  characteristic two, a homogeneous morphism of graded type `A` modules whose degree lifts to `0`,
  as a morphism of their `ℤ`-cochain specializations.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous.toGradedHomotopy`: in
  characteristic two, a homogeneous homotopy between such morphisms, as a homotopy between their
  `ℤ`-cochain specializations.

## Main results

* `TauCeti.UngradedAInfinityRightModule.IsGraded.isIntGraded_coarsenGrading`: a graded type `A`
  module is integer graded by the lifted gradings.
* `TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule_m` and
  `TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule_grading_piece`: the
  operations and the grading of the `ℤ`-graded module.
* `TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.isIntGraded_coarsenGrading`: a
  homogeneous morphism whose degree lifts to `0` is integer graded by the lifted gradings.
* `TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.component_toAInfinityRightModuleHom`:
  the components of the morphism of `ℤ`-cochain specializations.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous.isIntGraded_coarsenGrading` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous.component_toGradedHomotopy`: the
  same for homotopies.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings of `A∞` modules by `G`-sets) and §3.3 (the grading group of the bordered algebras and
  its central element `λ`).
-/

public section

namespace TauCeti

/-- **Integer lifts of homogeneous multilinear families.** Let `φ : G → ℤ` and `ψ : S → ℤ` be an
integer lift, with `φ(l) = 1` and `ψ(g · s) = ψ(s) - φ(g)`, and let `c` be a degree with
`φ(c) = 0`. A multilinear map `F` of `n` algebra inputs into the linear maps `M → M'` which sends
inputs of degrees `g₁, …, gₙ` and `s` to the degree `(g₁ ⋯ gₙ)⁻¹ · l^m · c⁻¹ · s` raises the lifted
degree by `-m`. The operations of type `A` modules have `c = 1` and `m = n - 1`, the components of
homogeneous morphisms `m = n`, and those of homogeneous homotopies `m = n + 1`. -/
private theorem apply_mem_coarsenGrading {R A M M' : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {G : Type*}
    [Group G] {S : Type*} [MulAction G S] {Ag : G → Submodule R A} {Mg : S → Submodule R M}
    {Mg' : S → Submodule R M'} {l c : G} (φ : G →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φ l = Multiplicative.ofAdd 1) (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd)
    (hc : φ c = 1) {n : ℕ} (F : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (M →ₗ[R] M'))
    (m : ℤ)
    (hF : ∀ (g : Fin n → G) (a : Fin n → A) (s : S) (x : M), (∀ i, a i ∈ Ag (g i)) →
      x ∈ Mg s → F a x ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ m • c⁻¹ • s))
    {e : Fin n → ℤ} {a : Fin n → A} {p : ℤ} {x : M}
    (ha : ∀ i, a i ∈ coarsenGrading Ag (fun g ↦ (φ g).toAdd) (e i))
    (hx : x ∈ coarsenGrading Mg ψ p) :
    F a x ∈ coarsenGrading Mg' ψ (p + ∑ i, e i - m) := by
  -- The module input: reduce to a homogeneous element `y` of a degree `s` over `p`.
  have hle : coarsenGrading Mg ψ p ≤ (coarsenGrading Mg' ψ (p + ∑ i, e i - m)).comap
      ((LinearMap.applyₗ (R := R)).flip (F a)) := by
    refine coarsenGrading_le_iff.2 fun s hs y hy ↦ ?_
    rw [Submodule.mem_comap, LinearMap.flip_apply, LinearMap.applyₗ_apply_apply]
    -- The algebra inputs lie in the coarsened pieces; by multilinearity it suffices to treat
    -- homogeneous inputs `b i ∈ Ag (g i)`.
    refine ((LinearMap.applyₗ (R := R) y).compMultilinearMap
      F).map_mem_of_mem_coarsenGrading ha fun g b hg hbg ↦ ?_
    rw [LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply]
    -- The lift of the degree `(g₁ ⋯ gₙ)⁻¹ · l^m · c⁻¹ · s` is `ψ(s) + φ(g₁) + ⋯ + φ(gₙ) - m`.
    have hdeg : ψ ((List.ofFn g).prod⁻¹ • l ^ m • c⁻¹ • s) = p + ∑ i, e i - m := by
      rw [hψ, hψ, hψ, ← hs, ← Finset.sum_congr rfl fun i _ ↦ hg i]
      simp only [map_inv, hc, inv_one, toAdd_one, sub_zero, map_zpow, hl, toAdd_zpow, toAdd_ofAdd,
        Int.zsmul_eq_mul, mul_one, map_list_prod, List.map_ofFn, List.prod_ofFn,
        Function.comp_apply, toAdd_inv, toAdd_prod, sub_neg_eq_add]
      ring
    exact hdeg ▸ le_coarsenGrading Mg' ψ _ (hF g b s y hbg hy)
  have hx' := hle hx
  rwa [Submodule.mem_comap, LinearMap.flip_apply, LinearMap.applyₗ_apply_apply] at hx'

namespace UngradedAInfinityRightModule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {G : Type*} [Group G] {S : Type*} [MulAction G S] {Ag : G → Submodule R A}
  {Mg : S → Submodule R M} {d : A →ₗ[R] A} {l : G} {Mm : UngradedAInfinityRightModule d M}

namespace IsGraded

/-- **A graded type `A` module is integer graded by an integer lift of its grading.** Let `φ` be
a homomorphism `G → ℤ` with `φ(l) = 1` and `ψ : S → ℤ` a map with `ψ(g · s) = ψ(s) - φ(g)`. Then
the operation `m_{n+1}` of a type `A` module graded by `Mg` over `Ag` has cohomological degree
`1 - n` for the lifted gradings, whose degree-`k` pieces are the sums of the pieces `Ag g` with
`φ(g) = k` and of the pieces `Mg s` with `ψ(s) = k`. -/
theorem isIntGraded_coarsenGrading (hMm : Mm.IsGraded Ag Mg l) (φ : G →* Multiplicative ℤ)
    (ψ : S → ℤ) (hl : φ l = Multiplicative.ofAdd 1)
    (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd) :
    Mm.IsIntGraded (coarsenGrading Ag fun g ↦ (φ g).toAdd) (coarsenGrading Mg ψ) := by
  rw [isIntGraded_iff]
  intro n e a p x ha hx
  convert apply_mem_coarsenGrading φ ψ hl hψ (map_one φ) (Mm.act n) ((n : ℤ) - 1)
    (fun g b s y hb hy ↦ by simpa only [inv_one, one_smul] using hMm.act_mem hb hy) ha hx
    using 2
  ring

/-- An element of degree `1` of the algebra, such as an idempotent of the bordered algebras, acts
through `m₂` with degree zero, for the coarsening of the grading of the module along any map. -/
theorem isHomogeneous_act_one (hMm : Mm.IsGraded Ag Mg l) {κ : Type*} [AddMonoid κ] (ψ : S → κ)
    {e : A} (he : e ∈ Ag 1) :
    LinearMap.IsHomogeneous (Mm.act 1 fun _ ↦ e) (coarsenGrading Mg ψ) (coarsenGrading Mg ψ) 0 :=
  LinearMap.isHomogeneous_coarsenGrading_iff.2 fun s _ hx ↦ by
    rw [add_zero]
    exact mem_coarsenGrading_of_mem ψ (by simpa using hMm.act_one_mem (a := fun _ ↦ e) he hx)

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜]

/-- **The `ℤ`-cochain specialization of a graded type `A` module**, in characteristic two. Let
`φ : G → ℤ` and `ψ : S → ℤ` be an integer lift of the grading of a type `A` module graded by `Mg`
over `Ag`, with `φ(l) = 1` and `ψ(g · s) = ψ(s) - φ(g)`. If the grading `𝒜` of a nonunital DG
algebra `(A, d)` is contained in the lifted grading of the algebra, `𝒜 k ⊆ ⨆_{φ(g) = k} Ag g`, and
`Mg` is an internal direct sum, the module is a `ℤ`-graded right `A∞` module over the `A∞` algebra
of `(A, d)`, graded by the lifted grading of the module and with the same operations
(`TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule_grading_piece`,
`TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule_m`).

The lift is an argument because it need not exist: the grading group `G(Z)` of a pointed matched
circle has none when its intersection form is nonzero, as in genus one, since a nonzero power of `λ`
is then a commutator (Lipshitz, Ozsváth and Thurston, (3.42)). -/
noncomputable def toAInfinityRightModule (hMm : Mm.IsGraded Ag Mg l)
    (φ : G →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φ l = Multiplicative.ofAdd 1)
    (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd) (h : IsNonUnitalDGAlgebra 𝒜 d)
    (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φ g).toAdd) k) (hM : DirectSum.IsInternal Mg) :
    AInfinityRightModule h.toAInfinityAlgebra M :=
  Mm.toAInfinityRightModule h ((⟨Mg, hM⟩ : InternalGrading R M S).coarsen ψ) <| by
    rw [InternalGrading.coarsen_piece]
    exact (hMm.isIntGraded_coarsenGrading φ ψ hl hψ).of_le h𝒜

variable (hMm : Mm.IsGraded Ag Mg l) (φ : G →* Multiplicative ℤ) (ψ : S → ℤ)
  (hl : φ l = Multiplicative.ofAdd 1) (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd)
  (h : IsNonUnitalDGAlgebra 𝒜 d) (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φ g).toAdd) k)
  (hM : DirectSum.IsInternal Mg)

/-- The degree-`k` piece of the `ℤ`-cochain specialization of a graded type `A` module is the sum
of the pieces `Mg s` with `ψ(s) = k`. -/
@[simp]
theorem toAInfinityRightModule_grading_piece :
    (hMm.toAInfinityRightModule φ ψ hl hψ h h𝒜 hM).grading.piece = coarsenGrading Mg ψ := by
  rw [toAInfinityRightModule, toAInfinityRightModule_grading, InternalGrading.coarsen_piece]

/-- The operation `m_{n+1}` of the `ℤ`-cochain specialization of a graded type `A` module is the
operation `m_{n+1}` of the type `A` module. -/
theorem toAInfinityRightModule_m (n : ℕ) (x : M) (a : Fin n → A) :
    (hMm.toAInfinityRightModule φ ψ hl hψ h h𝒜 hM).m (n + 1) x a = Mm.act n a x := by
  rw [toAInfinityRightModule, UngradedAInfinityRightModule.toAInfinityRightModule_m]

/-- Forgetting the grading of the `ℤ`-cochain specialization of a graded type `A` module gives
back the type `A` module. -/
@[simp]
theorem toUngradedAInfinityRightModule_toAInfinityRightModule :
    (hMm.toAInfinityRightModule φ ψ hl hψ h h𝒜 hM).toUngradedAInfinityRightModule = Mm := by
  rw [toAInfinityRightModule,
    UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule]

end IsGraded

end UngradedAInfinityRightModule

namespace UngradedAInfinityRightModuleHom

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {G : Type*} [Group G] {S : Type*} [MulAction G S]
  {Ag : G → Submodule R A} {Mg : S → Submodule R M} {Mg' : S → Submodule R M'} {d : A →ₗ[R] A}
  {l c : G} {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d M'}
  {f : UngradedAInfinityRightModuleHom Mm Mm'}

namespace IsHomogeneous

/-- **A homogeneous morphism of graded type `A` modules is integer graded by an integer lift.** Let
`φ` be a homomorphism `G → ℤ` with `φ(l) = 1` and `ψ : S → ℤ` a map with
`ψ(g · s) = ψ(s) - φ(g)`. A morphism homogeneous of a degree `c` with `φ(c) = 0`, such as a
homomorphism of graded modules (`c = 1`), has component `f_{n+1}` of cohomological degree `-n` for
the lifted gradings. -/
theorem isIntGraded_coarsenGrading (hf : f.IsHomogeneous Ag Mg Mg' l c)
    (φ : G →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φ l = Multiplicative.ofAdd 1)
    (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd) (hc : φ c = 1) :
    f.IsIntGraded (coarsenGrading Ag fun g ↦ (φ g).toAdd) (coarsenGrading Mg ψ)
      (coarsenGrading Mg' ψ) := isIntGraded_iff.2 fun n _ _ _ _ ha hx ↦
  apply_mem_coarsenGrading φ ψ hl hψ hc (f.map n) n
    (fun _ _ _ _ hb hy ↦ by simpa only [zpow_natCast] using hf.map_mem hb hy) ha hx

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜]

/-- **The `ℤ`-cochain specialization of a homogeneous morphism of graded type `A` modules**, in
characteristic two. Let `φ : G → ℤ` and `ψ : S → ℤ` be an integer lift of the gradings of two type
`A` modules graded by `Mg` and `Mg'` over `Ag`, with `φ(l) = 1` and `ψ(g · s) = ψ(s) - φ(g)`, under
the hypotheses of
`TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule`. A morphism between them
homogeneous of a degree `c` with `φ(c) = 0` is a morphism of their `ℤ`-cochain specializations,
with the same components
(`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.component_toAInfinityRightModuleHom`). -/
noncomputable def toAInfinityRightModuleHom (hf : f.IsHomogeneous Ag Mg Mg' l c)
    (hMm : Mm.IsGraded Ag Mg l) (hMm' : Mm'.IsGraded Ag Mg' l) (φ : G →* Multiplicative ℤ)
    (ψ : S → ℤ) (hl : φ l = Multiplicative.ofAdd 1)
    (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd) (hc : φ c = 1)
    (h : IsNonUnitalDGAlgebra 𝒜 d) (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φ g).toAdd) k)
    (hM : DirectSum.IsInternal Mg) (hM' : DirectSum.IsInternal Mg') :
    AInfinityRightModuleHom (hMm.toAInfinityRightModule φ ψ hl hψ h h𝒜 hM)
      (hMm'.toAInfinityRightModule φ ψ hl hψ h h𝒜 hM') :=
  f.toAInfinityRightModuleHom h _ _ <| by
    rw [InternalGrading.coarsen_piece, InternalGrading.coarsen_piece]
    exact (hf.isIntGraded_coarsenGrading φ ψ hl hψ hc).of_le h𝒜

variable (hf : f.IsHomogeneous Ag Mg Mg' l c) (hMm : Mm.IsGraded Ag Mg l)
  (hMm' : Mm'.IsGraded Ag Mg' l) (φ : G →* Multiplicative ℤ) (ψ : S → ℤ)
  (hl : φ l = Multiplicative.ofAdd 1) (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd)
  (hc : φ c = 1) (h : IsNonUnitalDGAlgebra 𝒜 d)
  (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φ g).toAdd) k) (hM : DirectSum.IsInternal Mg)
  (hM' : DirectSum.IsInternal Mg')

/-- The component of the `ℤ`-cochain specialization of a homogeneous morphism of graded type `A`
modules, with `n` algebra inputs, is the component `f_{n+1}` of the morphism. -/
@[simp]
theorem component_toAInfinityRightModuleHom (n : ℕ) (x : M) (a : Fin n → A) :
    (hf.toAInfinityRightModuleHom hMm hMm' φ ψ hl hψ hc h h𝒜 hM hM').component n x a =
      f.map n a x :=
  UngradedAInfinityRightModuleHom.component_toAInfinityRightModuleHom ..

end IsHomogeneous

namespace Homotopy.IsHomogeneous

variable {f g : UngradedAInfinityRightModuleHom Mm Mm'} {H : Homotopy f g}

/-- **A homogeneous homotopy of graded type `A` modules is integer graded by an integer lift.**
For an integer lift `φ`, `ψ` as in
`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.isIntGraded_coarsenGrading`, a homotopy
homogeneous for a degree `c` with `φ(c) = 0` has component `h_{n+1}` of cohomological degree
`-n - 1` for the lifted gradings. -/
theorem isIntGraded_coarsenGrading (hH : H.IsHomogeneous Ag Mg Mg' l c)
    (φ : G →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φ l = Multiplicative.ofAdd 1)
    (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd) (hc : φ c = 1) :
    H.IsIntGraded (coarsenGrading Ag fun g ↦ (φ g).toAdd) (coarsenGrading Mg ψ)
      (coarsenGrading Mg' ψ) := Homotopy.isIntGraded_iff.2 fun n _ _ _ _ ha hx ↦ by
  simpa only [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub] using
    apply_mem_coarsenGrading φ ψ hl hψ hc (H.map n) ((n + 1 : ℕ) : ℤ)
      (fun _ _ _ _ hb hy ↦ by simpa only [zpow_natCast] using hH.map_mem hb hy) ha hx

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜]

/-- **The `ℤ`-cochain specialization of a homogeneous homotopy of graded type `A` modules**, in
characteristic two. Under the hypotheses of
`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.toAInfinityRightModuleHom`, a homotopy
between two morphisms homogeneous of a degree `c` with `φ(c) = 0`, itself homogeneous for `c`, is
a homotopy between their `ℤ`-cochain specializations, with the same components
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous.component_toGradedHomotopy`). -/
noncomputable def toGradedHomotopy (hH : H.IsHomogeneous Ag Mg Mg' l c)
    (hf : f.IsHomogeneous Ag Mg Mg' l c) (hg : g.IsHomogeneous Ag Mg Mg' l c)
    (hMm : Mm.IsGraded Ag Mg l) (hMm' : Mm'.IsGraded Ag Mg' l) (φ : G →* Multiplicative ℤ)
    (ψ : S → ℤ) (hl : φ l = Multiplicative.ofAdd 1)
    (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd) (hc : φ c = 1)
    (h : IsNonUnitalDGAlgebra 𝒜 d) (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φ g).toAdd) k)
    (hM : DirectSum.IsInternal Mg) (hM' : DirectSum.IsInternal Mg') :
    AInfinityRightModuleHom.Homotopy
      (hf.toAInfinityRightModuleHom hMm hMm' φ ψ hl hψ hc h h𝒜 hM hM')
      (hg.toAInfinityRightModuleHom hMm hMm' φ ψ hl hψ hc h h𝒜 hM hM') :=
  H.toGradedHomotopy h _ _ _ _ <| by
    rw [InternalGrading.coarsen_piece, InternalGrading.coarsen_piece]
    exact (hH.isIntGraded_coarsenGrading φ ψ hl hψ hc).of_le h𝒜

variable (hH : H.IsHomogeneous Ag Mg Mg' l c) (hf : f.IsHomogeneous Ag Mg Mg' l c)
  (hg : g.IsHomogeneous Ag Mg Mg' l c) (hMm : Mm.IsGraded Ag Mg l)
  (hMm' : Mm'.IsGraded Ag Mg' l) (φ : G →* Multiplicative ℤ) (ψ : S → ℤ)
  (hl : φ l = Multiplicative.ofAdd 1) (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd)
  (hc : φ c = 1) (h : IsNonUnitalDGAlgebra 𝒜 d)
  (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φ g).toAdd) k) (hM : DirectSum.IsInternal Mg)
  (hM' : DirectSum.IsInternal Mg')

/-- The component of the `ℤ`-cochain specialization of a homogeneous homotopy of graded type `A`
modules, with `n` algebra inputs, is the component `h_{n+1}` of the homotopy. -/
@[simp]
theorem component_toGradedHomotopy (n : ℕ) (x : M) (a : Fin n → A) :
    (hH.toGradedHomotopy hf hg hMm hMm' φ ψ hl hψ hc h h𝒜 hM hM').component n x a =
      H.map n a x :=
  UngradedAInfinityRightModuleHom.Homotopy.component_toGradedHomotopy ..

end Homotopy.IsHomogeneous

end UngradedAInfinityRightModuleHom

end TauCeti
