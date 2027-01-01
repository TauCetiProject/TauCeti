/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.RingTheory.WittVector.Units
import TauCeti.Algebra.Module.ProjectiveLattice.Descent
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Quotient

/-!
# The functor of Witt vector lattices

Let `p` be a prime. For a reduced commutative ring `A`, the element `p` is a nonzerodivisor of the
Witt vectors `W(A)` (`WittVector.p_mem_nonZeroDivisors_of_isReduced`), so `W(A)` embeds in
`W(A)[1/p]`. The Witt vector lattice functor of `GL_n` sends a reduced ring `A` with `p = 0` to
the type of finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`
(`TauCeti.ProjectiveLattice (W A) (W A)[1/p] (Fin n → (W A)[1/p])`), and a ring map `A → A'` to
base change of lattices along `W(A) → W(A')`
(`TauCeti.ProjectiveLattice.awayNatCastBaseChange`). On perfect rings of characteristic `p`,
which are reduced, these are the points of the Witt vector affine Grassmannian of `GL_n` of Bhatt
and Scholze.

The standard lattice `W(A)ⁿ` is a natural point of this functor. Two lattices are commensurable,
so every lattice `Λ` satisfies the pole bounds `p ^ N W(A)ⁿ ⊆ Λ ⊆ p ^ (-N) W(A)ⁿ` for some `N`,
written without inverting `p` as `Λ.IsBoundedBy (p ^ N)`: `p ^ N • v ∈ Λ` for `v ∈ W(A)ⁿ` and
`p ^ N • v ∈ W(A)ⁿ` for `v ∈ Λ`. These bounds are preserved by base change, and the subfunctors
of lattices bounded by `p ^ N` form an increasing family exhausting the functor, whose bound `0`
term consists of the standard lattice alone.

## Main declarations

* `TauCeti.AffineGrassmannian.isReducedFpAlgebra p`: the reduced commutative rings in which
  `p = 0`, including the zero ring.
* `TauCeti.AffineGrassmannian.isReducedFpAlgebra_of_charP`,
  `TauCeti.AffineGrassmannian.isReducedFpAlgebra_of_ringHom`,
  `TauCeti.AffineGrassmannian.isReducedFpAlgebra_quotient`: reduced rings of characteristic `p`,
  reduced rings receiving a map from a ring with `p = 0`, and quotients of rings with `p = 0` by
  radical ideals, are such rings.
* `TauCeti.AffineGrassmannian.wittLatticeFunctor p n`: the functor of `W(A)`-lattices in
  `W(A)[1/p]ⁿ` on reduced rings with `p = 0`.
* `TauCeti.AffineGrassmannian.awayNatCastBaseChange_map_algebraMap`: the base change of a lattice
  over `W(k)` is functorial in the `k`-algebra.
* `TauCeti.AffineGrassmannian.wittLatticeFunctorStandard p n`: the standard lattice, as a natural
  point.
* `TauCeti.AffineGrassmannian.boundedWittLatticeSubfunctor p n N`: the lattices between
  `p ^ N W(A)ⁿ` and `p ^ (-N) W(A)ⁿ`.
* `TauCeti.AffineGrassmannian.map_mem_boundedWittLatticeSubfunctor_iff`: pole bounds are reflected
  along injective maps from a perfect ring.
* `TauCeti.AffineGrassmannian.mem_boundedWittLatticeSubfunctor_zero_iff`: the standard lattice is
  the only lattice in the bounded subfunctor of bound `N = 0`, i.e. bounded by `p ^ 0 = 1`.
* `TauCeti.AffineGrassmannian.iSup_boundedWittLatticeSubfunctor`: every lattice is bounded.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§8–9.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

universe u

variable (p : ℕ)

local notation "𝕎" => WittVector p

/-- The reduced commutative rings in which `p = 0`, the coefficient rings of the Witt vector
lattice functor. The zero ring is included. -/
def isReducedFpAlgebra : ObjectProperty CommRingCat.{u} :=
  fun A ↦ IsReduced A ∧ (p : A) = 0

variable {p} in
/-- A ring is a coefficient ring of the Witt vector lattice functor exactly when it is reduced and
`p = 0` in it. -/
theorem isReducedFpAlgebra_iff {A : CommRingCat.{u}} :
    isReducedFpAlgebra p A ↔ IsReduced A ∧ (p : A) = 0 :=
  Iff.rfl

variable {p} in
/-- A reduced ring of characteristic `p` is a coefficient ring of the Witt vector lattice functor.
For prime `p` the only other coefficient ring is the zero ring. -/
theorem isReducedFpAlgebra_of_charP {A : Type u} [CommRing A] [IsReduced A] [CharP A p] :
    isReducedFpAlgebra p (CommRingCat.of A) :=
  isReducedFpAlgebra_iff.mpr ⟨inferInstanceAs (IsReduced A), CharP.cast_eq_zero A p⟩

variable {p} in
/-- A reduced ring that receives a ring map from a ring with `p = 0` is a coefficient ring of the
Witt vector lattice functor. -/
theorem isReducedFpAlgebra_of_ringHom {A : Type*} {B : Type u} [CommRing A] [CommRing B]
    [IsReduced B] (f : A →+* B) (hA : (p : A) = 0) : isReducedFpAlgebra p (CommRingCat.of B) :=
  isReducedFpAlgebra_iff.mpr ⟨inferInstanceAs (IsReduced B), by
    rw [← map_natCast f, hA, map_zero]⟩

variable {p} in
/-- The quotient of a ring with `p = 0` by a radical ideal is a coefficient ring of the Witt vector
lattice functor. -/
theorem isReducedFpAlgebra_quotient {A : Type u} [CommRing A] (hA : (p : A) = 0) {J : Ideal A}
    (hJ : J.IsRadical) : isReducedFpAlgebra p (CommRingCat.of (A ⧸ J)) :=
  have := (Ideal.isRadical_iff_quotient_reduced J).mp hJ
  isReducedFpAlgebra_of_ringHom (Ideal.Quotient.mk J) hA

variable {p} [Fact p.Prime]

/-- The coefficient rings of the Witt vector lattice functor are reduced. -/
instance (A : (isReducedFpAlgebra.{u} p).FullSubcategory) : IsReduced A.obj :=
  (isReducedFpAlgebra_iff.mp A.property).1

variable (p) (n : ℕ)

/-- The functor of `GL_n`-lattices in Witt vectors: a reduced ring `A` with `p = 0` goes to the
type of finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`, and a ring map `A → A'` to base change
of lattices along `W(A) → W(A')`. An abbreviation so that the lattice structure and its instances
are available on its values. -/
noncomputable abbrev wittLatticeFunctor : (isReducedFpAlgebra.{u} p).FullSubcategory ⥤ Type u where
  obj A := ProjectiveLattice (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj))
    (Fin n → Localization.Away (p : 𝕎 A.obj))
  map f := ↾(ProjectiveLattice.awayNatCastBaseChange (WittVector.map f.hom.hom))
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro Λ
    simp [WittVector.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro Λ
    simp [WittVector.map_comp, ProjectiveLattice.awayNatCastBaseChange_comp]

variable {p n}

/-- A ring map acts on Witt vector lattices by base change along the induced map of Witt
vectors. -/
theorem wittLatticeFunctor_map_apply {A A' : (isReducedFpAlgebra.{u} p).FullSubcategory}
    (f : A ⟶ A') (Λ : (wittLatticeFunctor p n).obj A) :
    (wittLatticeFunctor p n).map f Λ = Λ.awayNatCastBaseChange (WittVector.map f.hom.hom) :=
  (rfl)

/-- The base change of a lattice along `k → S`, followed by the base change along a `k`-algebra map
`S → T`, is its base change along `k → T`. -/
@[simp]
theorem awayNatCastBaseChange_map_algebraMap {ι : Type*} [Finite ι] {k S T : Type*} [CommRing k]
    [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    [FaithfulSMul (𝕎 S) (Localization.Away (p : 𝕎 S))]
    [FaithfulSMul (𝕎 T) (Localization.Away (p : 𝕎 T))] (f : S →ₐ[k] T)
    (Λ : ProjectiveLattice (𝕎 k) (Localization.Away (p : 𝕎 k))
      (ι → Localization.Away (p : 𝕎 k))) :
    (Λ.awayNatCastBaseChange (WittVector.map (algebraMap k S))).awayNatCastBaseChange
        (WittVector.map (f : S →+* T)) =
      Λ.awayNatCastBaseChange (WittVector.map (algebraMap k T)) := by
  rw [← ProjectiveLattice.awayNatCastBaseChange_comp, ← WittVector.map_comp, f.comp_algebraMap]

variable (p n)

/-- The standard lattice `W(A)ⁿ` gives a point of the Witt vector lattice functor, natural in the
coefficient ring. -/
noncomputable def wittLatticeFunctorStandard :
    (Functor.const (isReducedFpAlgebra.{u} p).FullSubcategory).obj PUnit ⟶
      wittLatticeFunctor p n where
  app A := ↾fun _ ↦ ProjectiveLattice.standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)
  naturality A A' f := by
    apply ConcreteCategory.hom_ext
    intro _
    exact (ProjectiveLattice.awayNatCastBaseChange_standard (n := p) (ι := Fin n)
      (WittVector.map (p := p) f.hom.hom)).symm

/-- The natural standard lattice evaluated at a coefficient ring. -/
@[simp]
theorem wittLatticeFunctorStandard_app (A : (isReducedFpAlgebra.{u} p).FullSubcategory)
    (x : PUnit) :
    dsimp% (wittLatticeFunctorStandard p n).app A x =
      ProjectiveLattice.standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) :=
  (rfl)

/-- The subfunctor of Witt vector lattices `Λ` with `p ^ N W(A)ⁿ ⊆ Λ ⊆ p ^ (-N) W(A)ⁿ`, that is,
bounded by `p ^ N` (`TauCeti.ProjectiveLattice.IsBoundedBy`): `p ^ N` multiplies the standard
lattice into `Λ`, and `Λ` into the standard lattice. -/
noncomputable def boundedWittLatticeSubfunctor (N : ℕ) : Subfunctor (wittLatticeFunctor p n) where
  obj A := {Λ | Λ.IsBoundedBy (p ^ N : 𝕎 A.obj)}
  map f Λ hΛ := by
    have := hΛ.awayNatCastBaseChange (WittVector.map f.hom.hom)
    rwa [map_pow, map_natCast] at this

variable {p n} in
/-- A lattice lies in the bounded subfunctor of bound `N` exactly when it is bounded by `p ^ N`. -/
@[simp]
theorem mem_boundedWittLatticeSubfunctor {N : ℕ} {A : (isReducedFpAlgebra.{u} p).FullSubcategory}
    {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (boundedWittLatticeSubfunctor p n N).obj A ↔ Λ.IsBoundedBy (p ^ N : 𝕎 A.obj) :=
  Iff.rfl

variable {p n} in
/-- **Pole bounds are reflected along injective maps.** Let `A → A'` be injective with `A` perfect.
A lattice over `W(A)` has poles of order at most `N` exactly when its base change to `W(A')`
does. -/
theorem map_mem_boundedWittLatticeSubfunctor_iff
    {A A' : (isReducedFpAlgebra.{u} p).FullSubcategory} [PerfectRing A.obj p] (f : A ⟶ A')
    (hf : Function.Injective f.hom.hom) {N : ℕ} {Λ : (wittLatticeFunctor p n).obj A} :
    (wittLatticeFunctor p n).map f Λ ∈ (boundedWittLatticeSubfunctor p n N).obj A' ↔
      Λ ∈ (boundedWittLatticeSubfunctor p n N).obj A := by
  rw [mem_boundedWittLatticeSubfunctor, mem_boundedWittLatticeSubfunctor,
    wittLatticeFunctor_map_apply, ← ProjectiveLattice.isBoundedBy_awayNatCastBaseChange_iff
      (WittVector.map f.hom.hom)
      fun _ ↦ (WittVector.natCast_dvd_map_iff (isReducedFpAlgebra_iff.mp A.property).2 hf).mp,
    map_pow, map_natCast]

variable {p n} in
/-- The standard lattice is the only lattice in the bounded subfunctor of bound `N = 0`, i.e. the
only lattice bounded by `p ^ 0 = 1`. -/
theorem mem_boundedWittLatticeSubfunctor_zero_iff
    {A : (isReducedFpAlgebra.{u} p).FullSubcategory} {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (boundedWittLatticeSubfunctor p n 0).obj A ↔
      Λ = ProjectiveLattice.standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) := by
  rw [mem_boundedWittLatticeSubfunctor, pow_zero, ProjectiveLattice.isBoundedBy_one_iff]

/-- The bounded subfunctors increase with the bound. -/
theorem boundedWittLatticeSubfunctor_monotone :
    Monotone (boundedWittLatticeSubfunctor.{u} p n) := by
  intro N M hNM A Λ hΛ
  rw [mem_boundedWittLatticeSubfunctor] at hΛ ⊢
  rw [← Nat.sub_add_cancel hNM, pow_add]
  exact hΛ.mul_left _

/-- Every Witt vector lattice lies in some bounded subfunctor: a lattice and the standard lattice
are commensurable up to a power of `p`. -/
theorem iSup_boundedWittLatticeSubfunctor :
    ⨆ N, boundedWittLatticeSubfunctor.{u} p n N = ⊤ := by
  ext A Λ
  simp only [Subfunctor.iSup_obj, Subfunctor.top_obj, Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ :=
    ProjectiveLattice.exists_isBoundedBy (Submonoid.powers (p : 𝕎 A.obj)) Λ
  exact ⟨N, hN⟩

end TauCeti.AffineGrassmannian
