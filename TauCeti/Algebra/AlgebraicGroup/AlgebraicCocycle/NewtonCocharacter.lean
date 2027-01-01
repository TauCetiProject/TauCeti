/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicCocycle.Commutative
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Pairing
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.RationalCocharacter
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.GaloisPoints
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Newton points as homomorphisms on the group of characters

Let `1 → Lˣ → W → Gal(L/k) → 1` be an extension of groups and let `T = Spec H` be a commutative
affine group over `k`. Let `X` be the group of characters of `T` over `L`. A cocharacter of `T_L`
defines a homomorphism `X → ℤ`, by `TauCeti.MultiplicativeType.cocharacterOfBialgHom`. This file
reads the Newton point of a class of algebraic 1-cocycles of `W` in `T(L)` as the element of
`Hom(X, ℤ)` attached to it. It is fixed by `Gal(L/k)`. If `T` splits over `L`, it determines the
Newton point.

## Main definitions

* `TauCeti.AlgebraicH1.newtonCocharacter`: the Newton point of a class, as a homomorphism from the
  group of classes to `Hom(X, ℤ)`.

## Main results

* `TauCeti.AlgebraicH1.newtonCocharacter_map`: naturality in `T`.
* `TauCeti.AlgebraicH1.cocharacterAut_newtonCocharacter`: invariance under `Gal(L/k)`.
* `TauCeti.AlgebraicH1.ker_newtonCocharacter`: if `T` splits over `L` and `Gal(L/k)` is discrete,
  the classes with trivial Newton point are those from `H¹(Gal(L/k), T(L))`.
* `TauCeti.AlgebraicH1.newtonCocharacter_bijective`: if `L` has no zero divisors, `L ⊗[k] H` is
  torsion-free, `T` splits over `L` and `Gal(L/k)` is trivial, a class is the same as an element of
  `Hom(X, ℤ)`.
* `TauCeti.AlgebraicH1.ofNonabelianH1_bijective_of_forall_cocharacterAut_eq_imp_eq_zero`: if `T`
  splits over `L`, `Gal(L/k)` is discrete and fixes only the trivial cocharacter, every class comes
  from `H¹(Gal(L/k), T(L))`.
* `TauCeti.AlgebraicH1.ofNonabelianH1_bijective_of_cocharacterAut_eq_neg`: if `T` splits over `L`,
  `Gal(L/k)` is discrete and one of its elements acts on `Hom(X, ℤ)` by `-1`, every class comes from
  `H¹(Gal(L/k), T(L))`.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §§2.3–2.4.
-/

public section

open TauCeti.GaloisPoints TauCeti.MultiplicativeType WithConv
open scoped TensorProduct

namespace TauCeti.AlgebraicH1

section Defs

variable {k L W : Type*} [CommSemiring k] [CommRing L] [ConnectedSpace (PrimeSpectrum L)]
  [Algebra k L] [Group W] {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H H' : Type*} [CommSemiring H]
  [HopfAlgebra k H] [Coalgebra.IsCocomm k H] [CommSemiring H'] [HopfAlgebra k H']
  [Coalgebra.IsCocomm k H']

variable (S H) in
/-- **The Newton point of a class** for a commutative group `T = Spec H`, as an element of the group
`Hom(X, ℤ)`, where `X` is the group of characters of `T` over `L`. It is multiplicative in the
class. -/
noncomputable def newtonCocharacter :
    AlgebraicH1 S H →* Multiplicative (CocharacterGroup k L H) :=
  (cocharacterOfBialgHomMonoidHom k L L H).comp (newtonPointHom S H)

/-- The defining formula of `TauCeti.AlgebraicH1.newtonCocharacter`. -/
theorem newtonCocharacter_apply (x : AlgebraicH1 S H) :
    newtonCocharacter S H x = cocharacterOfBialgHomMonoidHom k L L H (newtonPointHom S H x) :=
  (rfl)

@[simp]
theorem newtonCocharacter_mk (b : AlgebraicCocycle S H) :
    newtonCocharacter S H (mk b) = .ofAdd (cocharacterOfBialgHom L b.newtonPoint) := by
  simp [newtonCocharacter_apply]

/-- **Naturality of the Newton point.** For a morphism `φ : H' →ₐc[k] H` of coordinate rings, the
map on classes acts on Newton points by the map on cocharacters. -/
@[simp]
theorem newtonCocharacter_map (φ : H' →ₐc[k] H) (x : AlgebraicH1 S H) :
    newtonCocharacter S H' (map φ x) =
      (cocharacterMap L φ).toAddMonoidHom.toMultiplicative (newtonCocharacter S H x) := by
  simp [newtonCocharacter_apply]

/-- **Newton points are invariant under `Gal(L/k)`.** -/
@[simp]
theorem cocharacterAut_newtonCocharacter (σ : L ≃ₐ[k] L) (x : AlgebraicH1 S H) :
    cocharacterAut H σ (newtonCocharacter S H x).toAdd = (newtonCocharacter S H x).toAdd := by
  rw [newtonCocharacter_apply, cocharacterOfBialgHomMonoidHom_apply, toAdd_ofAdd,
    ← cocharacterOfBialgHom_scalarConjCocharacter, scalarConjCocharacter_newtonPointHom]

/-- If `Gal(L/k)` fixes only the trivial element of `Hom(X, ℤ)`, all Newton points vanish. -/
theorem newtonCocharacter_eq_one_of_forall_cocharacterAut_eq_imp_eq_zero
    (h : ∀ l : CocharacterGroup k L H, (∀ σ : L ≃ₐ[k] L, cocharacterAut H σ l = l) → l = 0) :
    newtonCocharacter S H = 1 :=
  MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective <|
    h _ fun σ ↦ cocharacterAut_newtonCocharacter σ x

/-- If an element of `Gal(L/k)` acts on the cocharacters by `-1`, all Newton points vanish. -/
theorem newtonCocharacter_eq_one_of_cocharacterAut_eq_neg {σ : L ≃ₐ[k] L}
    (hneg : cocharacterAut H σ = AddEquiv.neg _) : newtonCocharacter S H = 1 :=
  newtonCocharacter_eq_one_of_forall_cocharacterAut_eq_imp_eq_zero fun _ hl ↦
    eq_zero_of_cocharacterAut_eq_neg hneg (hl σ)

/-- Let `L` have no zero divisors and let `L ⊗[k] H` be torsion-free over `L`, for instance let `L`
be a field. If `Spec H` splits over `L` and `Gal(L/k)` is trivial, for instance if `L = k`, a class
is the same as its Newton point, and every homomorphism `X → ℤ` is a Newton point. -/
theorem newtonCocharacter_bijective [NoZeroDivisors L] [Module.IsTorsionFree L (L ⊗[k] H)]
    [Subsingleton (L ≃ₐ[k] L)] (hsplit : SplitsOver k L H) :
    Function.Bijective (newtonCocharacter S H) := by
  rw [newtonCocharacter, MonoidHom.coe_comp]
  exact (cocharacterOfBialgHomMonoidHom_bijective hsplit).comp (newtonPointHom_bijective S H)

end Defs

variable {k L W : Type*} [Field k] [Field L] [Algebra k L] [Group W]
  {S : GroupExtension Lˣ W (L ≃ₐ[k] L)}

section Semiring

variable {H : Type*} [CommSemiring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]

/-- The classes from Galois cohomology have trivial Newton point. -/
@[simp]
theorem newtonCocharacter_ofNonabelianH1 (x : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    newtonCocharacter S H (ofNonabelianH1 x) = 1 := by
  rw [newtonCocharacter_apply, newtonPointHom_ofNonabelianH1, _root_.map_one]

/-- **The kernel of the Newton map is Galois cohomology** if `Spec H` splits over `L` and `Gal(L/k)`
is discrete, for instance if `L/k` is a finite extension. -/
theorem ker_newtonCocharacter [DiscreteTopology (L ≃ₐ[k] L)] (hsplit : SplitsOver k L H) :
    (newtonCocharacter S H).ker = (ofNonabelianH1Hom S H).range := by
  rw [range_ofNonabelianH1Hom_eq_ker_newtonPointHom, newtonCocharacter]
  exact MonoidHom.ker_comp_of_injective_of_monoid _ _
    (cocharacterOfBialgHomMonoidHom_bijective hsplit).injective

end Semiring

section Ring

variable {H : Type*} [CommRing H] [HopfAlgebra k H] [DiscreteTopology (L ≃ₐ[k] L)]

/-- If `T = Spec H` splits over `L`, `Gal(L/k)` is discrete and fixes only the trivial cocharacter,
every class comes from a unique class in `H¹(Gal(L/k), T(L))`. For a torus `T` the last condition
says that `T` is anisotropic, if `L/k` is a finite Galois extension. -/
theorem ofNonabelianH1_bijective_of_forall_cocharacterAut_eq_imp_eq_zero (hsplit : SplitsOver k L H)
    (h : ∀ l : CocharacterGroup k L H, (∀ σ : L ≃ₐ[k] L, cocharacterAut H σ l = l) → l = 0) :
    Function.Bijective (ofNonabelianH1 : _ → AlgebraicH1 S H) := by
  have := hsplit.isCocomm
  refine ⟨ofNonabelianH1_injective S H, fun x ↦ ?_⟩
  have hx : x ∈ (newtonCocharacter S H).ker := by
    rw [newtonCocharacter_eq_one_of_forall_cocharacterAut_eq_imp_eq_zero h, MonoidHom.ker_one]
    exact Subgroup.mem_top x
  simpa [ker_newtonCocharacter hsplit] using hx

/-- If `T = Spec H` splits over `L`, `Gal(L/k)` is discrete and one of its elements acts on the
cocharacters by `-1`, every class comes from a unique class in `H¹(Gal(L/k), T(L))`. -/
theorem ofNonabelianH1_bijective_of_cocharacterAut_eq_neg (hsplit : SplitsOver k L H)
    {σ : L ≃ₐ[k] L} (hneg : cocharacterAut H σ = AddEquiv.neg _) :
    Function.Bijective (ofNonabelianH1 : _ → AlgebraicH1 S H) :=
  ofNonabelianH1_bijective_of_forall_cocharacterAut_eq_imp_eq_zero hsplit fun _ hl ↦
    eq_zero_of_cocharacterAut_eq_neg hneg (hl σ)

end Ring

end TauCeti.AlgebraicH1
