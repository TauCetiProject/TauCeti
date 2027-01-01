/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicCocycle.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import TauCeti.GroupTheory.CrossedCocycle.NonabelianH1

/-!
# Classes of algebraic 1-cocycles

Let `1 → Lˣ → W → Gal(L/k) → 1` be an extension of groups and let `G` be an affine group over `k`.
This file studies the pointed set `H¹_alg(W, G(L))` of algebraic 1-cocycles `(ν, x)` of `W` in
`G(L)`, up to the action of `G(L)`. For the Weil group of an archimedean local field this is
Kottwitz's set `B(k, G)`.

The **Newton map** sends the class of `(ν, x)` to the conjugacy class of the cocharacter `ν`. A
class is **basic** if `ν` is central, that is, if `ν` factors through the center of `G`. Then `ν`
itself, and not only its conjugacy class, is an invariant of the class.

If `L/k` is finite, then `H¹(Gal(L/k), G(L))` embeds in `H¹_alg(W, G(L))` by inflation, and its
image is the kernel of the Newton map, the set of classes with trivial Newton point.

## Main definitions

* `TauCeti.AlgebraicH1 S H`: the classes of algebraic 1-cocycles of the extension `S` in the affine
  group with coordinate Hopf algebra `H`.
* `TauCeti.AlgebraicH1.lift`: the descent of an invariant map on algebraic 1-cocycles.
* `TauCeti.AlgebraicH1.map`: functoriality in `G`.
* `TauCeti.AlgebraicH1.newtonPoint`: the Newton map, natural in `G`
  (`TauCeti.AlgebraicH1.newtonPoint_map`).
* `TauCeti.AlgebraicH1.IsBasic`: the basic classes.
* `TauCeti.AlgebraicH1.ofNonabelianH1`: the map from `H¹(Gal(L/k), G(L))`.

## Main results

* `TauCeti.AlgebraicH1.smul_newtonPoint`: the values of the Newton map are Galois-invariant.
* `TauCeti.AlgebraicH1.IsBasic.newtonPoint_eq`: the Newton point of a basic class is well defined.
* `TauCeti.AlgebraicH1.IsBasic.scalarConjCocharacter_newtonPoint`: for a basic class, the
  cocharacter itself is Galois-invariant.
* `TauCeti.AlgebraicH1.IsBasic.map`: dominant homomorphisms preserve basic classes.
* `TauCeti.AlgebraicH1.ofNonabelianH1_injective` and
  `TauCeti.AlgebraicH1.mem_range_ofNonabelianH1_iff`: `H¹(Gal(L/k), G(L))` is the kernel of the
  Newton map.
* `TauCeti.AlgebraicH1.newtonPoint_bijective`: if `Gal(L/k)` is trivial, `H¹_alg(W, G(L))` is the
  set of conjugacy classes of cocharacters.
* `TauCeti.AlgebraicH1.newtonPoint_eq_trivial_iff_exists_inflate`: over commutative semirings,
  the classes with trivial Newton point are represented by inflated crossed cocycles.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §§2.3–2.7, §10.
-/

public section

open MulAction TauCeti.GaloisPoints WithConv
open scoped TensorProduct

namespace TauCeti

section Defs

variable {k L W : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [Group W]

/-- The set `H¹_alg(W, G(L))` of **classes of algebraic 1-cocycles** of an extension
`1 → Lˣ → W → Gal(L/k) → 1` in the points `G(L)` of the affine group `G` over `k` with coordinate
Hopf algebra `H`: the orbits of `G(L)`. -/
abbrev AlgebraicH1 (S : GroupExtension Lˣ W (L ≃ₐ[k] L)) (H : Type*) [CommSemiring H]
    [HopfAlgebra k H] : Type _ :=
  orbitRel.Quotient (GaloisPoints k H L) (AlgebraicCocycle S H)

namespace AlgebraicH1

variable {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H H' : Type*} [CommSemiring H]
  [HopfAlgebra k H] [CommSemiring H'] [HopfAlgebra k H']

/-- The class of an algebraic 1-cocycle. -/
noncomputable def mk (b : AlgebraicCocycle S H) : AlgebraicH1 S H := Quotient.mk _ b

/-- The orbit of an algebraic 1-cocycle is written as its class `mk b`. -/
@[simp]
theorem quotientMk_eq_mk (b : AlgebraicCocycle S H) : (Quotient.mk _ b : AlgebraicH1 S H) = mk b :=
  (rfl)

theorem mk_surjective : Function.Surjective (mk : AlgebraicCocycle S H → AlgebraicH1 S H) :=
  Quotient.mk_surjective

/-- To prove a property of every class, it suffices to prove it for the class of each algebraic
1-cocycle. -/
@[elab_as_elim]
theorem induction_on {motive : AlgebraicH1 S H → Prop} (x : AlgebraicH1 S H)
    (h : ∀ b, motive (mk b)) : motive x :=
  Quotient.inductionOn x h

/-- Two algebraic 1-cocycles have the same class exactly when `G(L)` carries one to the other. -/
theorem mk_eq_mk_iff {b b' : AlgebraicCocycle S H} :
    mk b = mk b' ↔ ∃ g : GaloisPoints k H L, g • b = b' :=
  TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq

@[simp]
theorem mk_smul (g : GaloisPoints k H L) (b : AlgebraicCocycle S H) : mk (g • b) = mk b :=
  (mk_eq_mk_iff.mpr ⟨g, rfl⟩).symm

/-- **Descent to classes.** A map on algebraic 1-cocycles that is invariant under `G(L)` descends to
`H¹_alg(W, G(L))`. -/
noncomputable def lift {α : Type*} (f : AlgebraicCocycle S H → α)
    (hf : ∀ (g : GaloisPoints k H L) b, f (g • b) = f b) : AlgebraicH1 S H → α :=
  TauCeti.MulAction.orbitRelQuotientLift f hf

section Lift

variable {α : Type*} {f : AlgebraicCocycle S H → α}
  {hf : ∀ (g : GaloisPoints k H L) b, f (g • b) = f b}

@[simp]
theorem lift_mk (b : AlgebraicCocycle S H) : lift f hf (mk b) = f b :=
  TauCeti.MulAction.orbitRelQuotientLift_mk b

/-- A map on `H¹_alg(W, G(L))` is the descent of `f` exactly when it sends the class of `b` to
`f b`. -/
theorem eq_lift_iff {F : AlgebraicH1 S H → α} : F = lift f hf ↔ ∀ b, F (mk b) = f b :=
  TauCeti.MulAction.eq_orbitRelQuotientLift_iff.trans funext_iff

end Lift

/-- The base point of `H¹_alg(W, G(L))`, the class of the trivial algebraic 1-cocycle. -/
noncomputable instance : One (AlgebraicH1 S H) := ⟨Quotient.mk _ 1⟩

variable (S H) in
@[simp]
theorem mk_one : mk (1 : AlgebraicCocycle S H) = 1 :=
  (rfl)

/-! ### Functoriality -/

/-- The map `H¹_alg(W, G(L)) → H¹_alg(W, G'(L))` of a homomorphism `G → G'` over `k`, given by its
coordinate map `φ`. -/
noncomputable def map (φ : H' →ₐc[k] H) : AlgebraicH1 S H → AlgebraicH1 S H' :=
  MulActionHom.orbitRelQuotientMap (σ := GaloisPoints.map L φ)
    ⟨AlgebraicCocycle.map φ, AlgebraicCocycle.map_smul φ⟩

@[simp]
theorem map_mk (φ : H' →ₐc[k] H) (b : AlgebraicCocycle S H) : map φ (mk b) = mk (b.map φ) :=
  MulActionHom.orbitRelQuotientMap_mk _ b

@[simp]
theorem map_one (φ : H' →ₐc[k] H) : map φ (1 : AlgebraicH1 S H) = 1 := by
  rw [← mk_one, map_mk, AlgebraicCocycle.map_one, mk_one]

variable (S H) in
@[simp]
theorem map_id : (map (BialgHom.id k H) : AlgebraicH1 S H → _) = id := by
  refine mk_surjective.injective_comp_right (funext fun b ↦ ?_)
  simp

@[simp]
theorem map_comp {H'' : Type*} [CommSemiring H''] [HopfAlgebra k H''] (φ : H' →ₐc[k] H)
    (ψ : H'' →ₐc[k] H') (x : AlgebraicH1 S H) : map (φ.comp ψ) x = map ψ (map φ x) := by
  obtain ⟨b, rfl⟩ := mk_surjective x
  simp [AlgebraicCocycle.map_comp]

/-! ### The Newton map -/

/-- The **Newton map**: the class of `(ν, x)` goes to the conjugacy class of the cocharacter `ν`.
The set of conjugacy classes is the unbundled form of `TauCeti.CocharacterClass (.of L (L ⊗[k] H))`,
without its restriction on the universes of `L` and `H`; see
`TauCeti.GaloisPoints.cocharacterClassEquiv`. -/
noncomputable def newtonPoint : AlgebraicH1 S H →
    orbitRel.Quotient (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] LaurentPolynomial L) :=
  MulActionHom.orbitRelQuotientMap (σ := id)
    ⟨AlgebraicCocycle.newtonPoint, AlgebraicCocycle.newtonPoint_smul⟩

@[simp]
theorem newtonPoint_mk (b : AlgebraicCocycle S H) :
    newtonPoint (mk b) = Quotient.mk _ b.newtonPoint :=
  MulActionHom.orbitRelQuotientMap_mk _ b

/-- The Newton point of the base point is trivial. -/
@[simp]
theorem newtonPoint_one :
    newtonPoint (1 : AlgebraicH1 S H) = Quotient.mk _ (trivialCocharacter L (L ⊗[k] H)) := by
  rw [← mk_one, newtonPoint_mk, AlgebraicCocycle.newtonPoint_one]

/-- **The Newton map is natural in `G`**: a homomorphism `f : G → G'` over `k` carries the Newton
point of a class to that of its image. -/
@[simp]
theorem newtonPoint_map (φ : H' →ₐc[k] H) (x : AlgebraicH1 S H) :
    newtonPoint (map φ x) = mapCocharacterQuotient φ (newtonPoint x) := by
  obtain ⟨b, rfl⟩ := mk_surjective x
  rw [map_mk, newtonPoint_mk, newtonPoint_mk, AlgebraicCocycle.newtonPoint_map,
    mapCocharacterQuotient_mk]

/-- **The Newton point is Galois-invariant**: this is the relation `Ad(x(w)) ∘ σ(ν) = ν` on
conjugacy classes. -/
@[simp]
theorem smul_newtonPoint (σ : L ≃ₐ[k] L) (x : AlgebraicH1 S H) :
    σ • x.newtonPoint = x.newtonPoint := by
  obtain ⟨b, rfl⟩ := mk_surjective x
  obtain ⟨w, rfl⟩ := S.rightHom_surjective σ
  rw [newtonPoint_mk, smul_quotientMk_cocharacter,
    TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  exact ⟨b.toCrossedCocycle w, b.apply_smul_scalarConjCocharacter w⟩

/-- **Classes for a trivial Galois group.** If `Gal(L/k)` is trivial, for instance if `L = k`, an
algebraic 1-cocycle is the same as its Newton point, so the Newton map identifies `H¹_alg(W, G(L))`
with the set of conjugacy classes of cocharacters of `G_L`. -/
theorem newtonPoint_bijective [Subsingleton (L ≃ₐ[k] L)] :
    Function.Bijective (newtonPoint : AlgebraicH1 S H → _) :=
  ⟨MulActionHom.orbitRelQuotientMap_injective _
    AlgebraicCocycle.newtonPoint_bijective.injective Function.surjective_id,
    MulActionHom.orbitRelQuotientMap_surjective _ AlgebraicCocycle.newtonPoint_bijective.surjective⟩

/-- A class has trivial Newton point exactly when an inflated crossed cocycle of `Gal(L/k)`
represents it. No topology on the Galois group is required. -/
theorem newtonPoint_eq_trivial_iff_exists_inflate {x : AlgebraicH1 S H} :
    x.newtonPoint = Quotient.mk _ (trivialCocharacter L (L ⊗[k] H)) ↔
      ∃ c : CrossedCocycle (MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)),
        mk (AlgebraicCocycle.inflate S c) = x := by
  constructor
  · intro hx
    obtain ⟨b, rfl⟩ := mk_surjective x
    rw [newtonPoint_mk, quotientMk_eq_quotientMk_trivialCocharacter_iff] at hx
    obtain ⟨c, hc⟩ := AlgebraicCocycle.mem_range_inflate_iff.mpr hx
    exact ⟨c, congrArg mk hc⟩
  · rintro ⟨c, rfl⟩
    simp

end AlgebraicH1

end Defs

namespace AlgebraicH1

/-! ### Basic classes -/

section Basic

variable {k L W : Type*} [CommSemiring k] [CommRing L] [Algebra k L] [Group W]
  {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H : Type*} [CommSemiring H] [HopfAlgebra k H]

/-- **Basic classes.** A class of algebraic 1-cocycles is *basic* if the Newton point `ν` of its
elements is central, that is, if it factors through the center of `G`. -/
def IsBasic (x : AlgebraicH1 S H) : Prop :=
  lift (fun b : AlgebraicCocycle S H ↦
      HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv b.newtonPoint.toAlgHom))
    (fun g _ ↦ propext (isCentralPoint_smul_cocharacter_iff g)) x

/-- The class of `(ν, x)` is basic exactly when `ν` is central. -/
@[simp]
theorem isBasic_mk_iff {b : AlgebraicCocycle S H} : (mk b).IsBasic ↔
    HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv b.newtonPoint.toAlgHom) :=
  iff_of_eq (lift_mk b)

/-- **The Newton point of a basic class** is an invariant of the class, and not only its conjugacy
class. -/
theorem IsBasic.newtonPoint_eq {b b' : AlgebraicCocycle S H} (hb : (mk b).IsBasic)
    (h : mk b = mk b') : b.newtonPoint = b'.newtonPoint := by
  have he := congrArg newtonPoint h.symm
  rw [newtonPoint_mk, newtonPoint_mk,
    quotientMk_eq_quotientMk_iff_of_isCentralPoint (isBasic_mk_iff.mp hb)] at he
  exact he.symm

-- Keep this rewrite explicit because it needs a proof of basicness for the class.
/-- For a basic class, every Galois automorphism fixes the cocharacter of each representative. -/
theorem IsBasic.scalarConjCocharacter_newtonPoint {b : AlgebraicCocycle S H}
    (hb : (mk b).IsBasic) (σ : L ≃ₐ[k] L) :
    b.newtonPoint.scalarConjCocharacter σ = b.newtonPoint := by
  have h := smul_newtonPoint σ (mk b)
  rw [newtonPoint_mk, smul_quotientMk_cocharacter,
    quotientMk_eq_quotientMk_iff_of_isCentralPoint (isBasic_mk_iff.mp hb)] at h
  exact h

/-- If `G` is commutative, every class is basic. -/
theorem isBasic_of_isCocomm [Coalgebra.IsCocomm k H] (x : AlgebraicH1 S H) : x.IsBasic := by
  obtain ⟨b, rfl⟩ := mk_surjective x
  exact isBasic_mk_iff.mpr (HopfAlgebra.isCentralPoint_of_isCocomm (R := L) (H := L ⊗[k] H) _)

/-- A class with trivial Newton point is basic. -/
theorem isBasic_of_newtonPoint_eq_quotientMk_trivialCocharacter {x : AlgebraicH1 S H}
    (hx : x.newtonPoint = Quotient.mk _ (trivialCocharacter L (L ⊗[k] H))) : x.IsBasic := by
  obtain ⟨b, rfl⟩ := mk_surjective x
  rw [newtonPoint_mk, quotientMk_eq_quotientMk_trivialCocharacter_iff] at hx
  rw [isBasic_mk_iff, hx, BialgHom.toAlgHom_convOne]
  exact HopfAlgebra.isCentralPoint_one

variable (S H) in
/-- The base point is basic. -/
@[simp]
theorem isBasic_one : (1 : AlgebraicH1 S H).IsBasic :=
  isBasic_of_newtonPoint_eq_quotientMk_trivialCocharacter newtonPoint_one

/-- **Dominant homomorphisms preserve basic classes.** Let `φ` be the coordinate map of a
homomorphism `G → G'`. If `φ` is injective and `L` is flat over `k`, for instance if `k` is a field,
then `H¹_alg(W, G(L)) → H¹_alg(W, G'(L))` sends basic classes to basic classes. -/
theorem IsBasic.map [Module.Flat k L] {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    {φ : H' →ₐc[k] H} (hφ : Function.Injective φ) {x : AlgebraicH1 S H} (hx : x.IsBasic) :
    (x.map φ).IsBasic := by
  obtain ⟨b, rfl⟩ := mk_surjective x
  rw [map_mk, isBasic_mk_iff, AlgebraicCocycle.newtonPoint_map]
  exact (isBasic_mk_iff.mp hx).comp_tensorProduct_map_of_injective hφ

end Basic

/-! ### Galois cohomology and the kernel of the Newton map -/

section NonabelianH1

variable {k L W : Type*} [Field k] [Field L] [Algebra k L] [Group W]
  {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H H' : Type*} [CommSemiring H]
  [HopfAlgebra k H] [CommSemiring H'] [HopfAlgebra k H']

/-- **The map from Galois cohomology**: `H¹(Gal(L/k), G(L)) → H¹_alg(W, G(L))` is given by
inflation of 1-cocycles from `Gal(L/k)` to `W`. -/
noncomputable def ofNonabelianH1 :
    NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L) → AlgebraicH1 S H :=
  NonabelianH1.lift (fun c ↦ mk (.inflate S (c.toCrossedCocycle fun _ _ ↦ by simp))) fun c d h ↦ by
    obtain ⟨g, hg⟩ := (NonabelianH1.Cocycle.equiv_iff_exists_smul_toCrossedCocycle_eq
      (α := MulDistribMulAction.toMulAut (L ≃ₐ[k] L) (GaloisPoints k H L)) fun _ _ ↦ by simp).mp h
    exact mk_eq_mk_iff.mpr ⟨g, by rw [← AlgebraicCocycle.inflate_smul, hg]⟩

@[simp]
theorem ofNonabelianH1_mk (c : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    (ofNonabelianH1 (.mk c) : AlgebraicH1 S H) =
      mk (.inflate S (c.toCrossedCocycle fun _ _ ↦ by simp)) :=
  NonabelianH1.lift_mk ..

variable (S H) in
@[simp]
theorem ofNonabelianH1_one : (ofNonabelianH1 1 : AlgebraicH1 S H) = 1 := by
  rw [← NonabelianH1.mk_one, ofNonabelianH1_mk, NonabelianH1.Cocycle.toCrossedCocycle_one,
    AlgebraicCocycle.inflate_one, mk_one]

/-- The classes from Galois cohomology have trivial Newton point. -/
@[simp]
theorem newtonPoint_ofNonabelianH1 (x : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    (ofNonabelianH1 x : AlgebraicH1 S H).newtonPoint =
      Quotient.mk _ (trivialCocharacter L (L ⊗[k] H)) := by
  obtain ⟨c, rfl⟩ := NonabelianH1.mk_surjective x
  rw [ofNonabelianH1_mk, newtonPoint_mk, AlgebraicCocycle.newtonPoint_inflate]

/-- The classes from Galois cohomology are basic. -/
@[simp]
theorem isBasic_ofNonabelianH1 (x : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    (ofNonabelianH1 x : AlgebraicH1 S H).IsBasic :=
  isBasic_of_newtonPoint_eq_quotientMk_trivialCocharacter (newtonPoint_ofNonabelianH1 x)

variable (S H) in
/-- **Galois cohomology embeds in the classes of algebraic 1-cocycles.** -/
theorem ofNonabelianH1_injective :
    Function.Injective (ofNonabelianH1 : _ → AlgebraicH1 S H) := by
  intro x y h
  obtain ⟨c, rfl⟩ := NonabelianH1.mk_surjective x
  obtain ⟨d, rfl⟩ := NonabelianH1.mk_surjective y
  rw [ofNonabelianH1_mk, ofNonabelianH1_mk, mk_eq_mk_iff] at h
  obtain ⟨g, hg⟩ := h
  rw [← AlgebraicCocycle.inflate_smul] at hg
  exact NonabelianH1.mk_eq_mk_iff.mpr <| NonabelianH1.Cocycle.equiv_iff.mp <|
    (NonabelianH1.Cocycle.equiv_iff_exists_smul_toCrossedCocycle_eq fun _ _ ↦ by simp).mpr
      ⟨g, AlgebraicCocycle.inflate_injective S H hg⟩

/-- **The kernel of the Newton map is Galois cohomology**: if `Gal(L/k)` is discrete, for instance
if `L/k` is a finite extension of fields, the classes with trivial Newton point are those that come
from `H¹(Gal(L/k), G(L))`. -/
theorem mem_range_ofNonabelianH1_iff [DiscreteTopology (L ≃ₐ[k] L)] {x : AlgebraicH1 S H} :
    x ∈ Set.range (ofNonabelianH1 : _ → AlgebraicH1 S H) ↔
      x.newtonPoint = Quotient.mk _ (trivialCocharacter L (L ⊗[k] H)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact newtonPoint_ofNonabelianH1 x
  · intro hx
    obtain ⟨c, rfl⟩ := newtonPoint_eq_trivial_iff_exists_inflate.mp hx
    refine ⟨.mk (CrossedCocycle.nonabelianCocycleEquiv (fun _ _ ↦ by simp) c), ?_⟩
    rw [ofNonabelianH1_mk, ← CrossedCocycle.nonabelianCocycleEquiv_symm_apply,
      Equiv.symm_apply_apply]

/-- Functoriality in `G` is compatible with the map from Galois cohomology. -/
@[simp]
theorem map_ofNonabelianH1 (φ : H' →ₐc[k] H)
    (x : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H L)) :
    map φ (ofNonabelianH1 x : AlgebraicH1 S H) = ofNonabelianH1
      (NonabelianH1.map (.id _) (GaloisPoints.map L φ) (fun σ g ↦ by simp) x) := by
  obtain ⟨c, rfl⟩ := NonabelianH1.mk_surjective x
  rw [ofNonabelianH1_mk, map_mk, NonabelianH1.map_mk, ofNonabelianH1_mk,
    AlgebraicCocycle.map_inflate]
  exact congrArg _ (congrArg _ (CrossedCocycle.ext fun σ ↦ by simp))

end NonabelianH1

end AlgebraicH1

end TauCeti
