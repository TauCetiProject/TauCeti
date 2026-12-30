/-
Copyright (c) 2026 The Tau Ceti contributors and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.CanonicalAlgebraDimension
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.FDRep.Semisimple
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Equivalence
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RepresentationTheory.FDRep.Rigid
public import TauCeti.RepresentationTheory.Rep.Projective
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Mathlib.Tactic.FinCases
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.SimpleModule.Rank
public import TauCeti.CategoryTheory.Projective.Cover
public import TauCeti.CategoryTheory.Subobject.Functor
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import TauCeti.Algebra.Category.ModuleCat.Noetherian

/-!
# The characteristic-two canonical algebra

Finite-dimensional representations of C₂ and C₂ × C₂ give the actual
diagonal-restriction, coinduction, projective-cover and composition-factor witness.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory
open scoped ModuleCat.Algebra TensorProduct

namespace TauCeti.CanonicalAlgebraDimension

namespace CharacteristicTwo

/-- The actual cyclic group of order two, written multiplicatively. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The exterior group modelling the Deligne product of representation categories. -/
abbrev H := C₂ × C₂

/-- The nonidentity element of C₂. -/
def generator : C₂ := Multiplicative.ofAdd 1

theorem twoElements (g : C₂) : g = 1 ∨ g = generator := by
  fin_cases g <;> decide

theorem generator_sq : generator * generator = 1 := by decide

theorem generator_inv : generator⁻¹ = generator := by decide

theorem inverse_self (g : C₂) : g⁻¹ = g := by
  rcases twoElements g with rfl | rfl
  · exact inv_one
  · exact generator_inv

/-- The quotient by the diagonal subgroup. Its fibers are precisely diagonal cosets. -/
def quotient : H →* C₂ where
  toFun p := p.1 * p.2⁻¹
  map_one' := by simp
  map_mul' p q := by simp [mul_assoc, mul_left_comm, mul_comm]

/-- The diagonal embedding of the actual cyclic group. -/
def diagonal : C₂ →* H where
  toFun g := (g, g)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem quotient_eq_iff (p q : H) : quotient p = quotient q ↔
    ∃ g : C₂, p = (g * q.1, g * q.2) := by
  constructor
  · intro h
    refine ⟨p.2 * q.2⁻¹, ?_⟩
    apply Prod.ext
    · change p.1 * p.2⁻¹ = q.1 * q.2⁻¹ at h
      calc
        p.1 = (p.1 * p.2⁻¹) * p.2 := by simp
        _ = (q.1 * q.2⁻¹) * p.2 := by rw [h]
        _ = (p.2 * q.2⁻¹) * q.1 := by ac_rfl
    · simp
  · rintro ⟨g, rfl⟩
    change (g * q.1) * (g * q.2)⁻¹ = q.1 * q.2⁻¹
    rw [mul_inv_rev]
    calc
      (g * q.1) * (q.2⁻¹ * g⁻¹) = (g * g⁻¹) * (q.1 * q.2⁻¹) := by ac_rfl
      _ = q.1 * q.2⁻¹ := by simp

variable (k : Type) [Field k]

/-- Functions on the regular group, with the actual translation action. -/
def regularFunctions : Representation k C₂ (C₂ → k) where
  toFun g :=
    { toFun := fun v x ↦ v (g⁻¹ * x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext v x; simp
  map_mul' g h := by ext v x; simp [mul_assoc]

/-- Functions on diagonal cosets with the quotient translation action of C₂ × C₂. -/
def cosetFunctions : Representation k H (C₂ → k) := (regularFunctions k).comp quotient

/-- The canonical coset-function object in the exterior representation category. -/
abbrev A : Rep k H := Rep.of (cosetFunctions k)

/-- The regular translation representation on functions on C₂. -/
abbrev regular : Rep k C₂ := Rep.of (regularFunctions k)

/-- Diagonal restriction is the actual representation restriction functor. -/
abbrev T : Rep k H ⥤ Rep k C₂ := Rep.resFunctor diagonal

/-- The finite-dimensional coset-function representation. -/
abbrev finiteA : FDRep k H := FDRep.of (cosetFunctions k)

/-- The finite-dimensional regular-function representation. -/
abbrev finiteRegular : FDRep k C₂ := FDRep.of (regularFunctions k)

/-- The regular functions are isomorphic to the genuine free regular representation. -/
def regularIso : Rep.leftRegular k C₂ ≅ regular k := Rep.mkIso <|
  Representation.Equiv.mk
    ((MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k C₂))
    fun g ↦ by
      apply LinearMap.ext
      intro v
      funext x
      exact Representation.coeff_ofMulAction g v x

instance : Projective (regular k) :=
  Projective.of_iso (regularIso k) Rep.leftRegular_projective

theorem diagonal_action (g : C₂) (v : C₂ → k) : cosetFunctions k (diagonal g) v = v := by
  ext x
  simp [cosetFunctions, regularFunctions, quotient, diagonal]

/-- The coinduced carrier is precisely the functions on diagonal cosets. -/
def coindCosetEquiv : Representation.coindV diagonal (Representation.trivial k C₂ k) ≃ₗ[k]
    (C₂ → k) where
  toFun f x := f (x, 1)
  invFun v := ⟨fun p ↦ v (quotient p), by
    intro g p
    change v (quotient (g * p.1, g * p.2)) = v (quotient p)
    congr 1
    exact (quotient_eq_iff _ p).mpr ⟨g, rfl⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext p
    have hp : diagonal p.2 * (quotient p, 1) = p := by
      apply Prod.ext
      · change p.2 * (p.1 * p.2⁻¹) = p.1
        calc
          _ = p.1 * (p.2 * p.2⁻¹) := by ac_rfl
          _ = p.1 := by simp
      · simp [diagonal]
    have hf := f.property p.2 (quotient p, 1)
    change f (diagonal p.2 * (quotient p, 1)) = f (quotient p, 1) at hf
    rw [hp] at hf
    exact hf.symm
  right_inv v := by funext x; simp [quotient]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual right adjoint of diagonal restriction at the unit has the coset carrier. -/
def canonicalAIso : Rep.coind diagonal (Rep.trivial k C₂ k) ≅ A k :=
  Rep.mkIso <| Representation.Equiv.mk (coindCosetEquiv k) fun g ↦ by
    apply LinearMap.ext
    intro f
    funext x
    change f ((x, 1) * g) = f ((quotient g)⁻¹ * x, 1)
    have hp : diagonal g.2 * ((quotient g)⁻¹ * x, 1) = (x, 1) * g := by
      apply Prod.ext
      · change g.2 * ((g.1 * g.2⁻¹)⁻¹ * x) = x * g.1
        rw [inverse_self g.2, mul_inv_rev, inverse_self g.1, inverse_self g.2]
        calc
          _ = x * g.1 * (g.2 * g.2) := by ac_rfl
          _ = x * g.1 := by
            have hg : g.2 * g.2 = 1 := by
              calc
                _ = g.2 * g.2⁻¹ := by rw [inverse_self]
                _ = 1 := mul_inv_cancel g.2
            rw [hg, mul_one]
      · simp [diagonal]
    have hf := f.property g.2 ((quotient g)⁻¹ * x, 1)
    change f (diagonal g.2 * ((quotient g)⁻¹ * x, 1)) = f ((quotient g)⁻¹ * x, 1) at hf
    rw [hp] at hf
    exact hf

/-- The landed restriction/coinduction adjunction for the diagonal embedding. -/
abbrev diagonalAdjunction : T k ⊣ Rep.coindFunctor k diagonal :=
  Rep.resCoindAdjunction k diagonal

/-- Diagonal restriction on finite-dimensional representations. -/
abbrev finiteT : FDRep k H ⥤ FDRep k C₂ := Action.res (FGModuleCat k) diagonal

/-- Coinduction remains finite dimensional because the exterior group is finite. -/
def finiteR : FDRep k C₂ ⥤ FDRep k H where
  obj X := FDRep.of (Representation.coind diagonal X.ρ)
  map f := FDRep.forget₂HomLinearEquiv _ _
    ((Rep.coindFunctor k diagonal).map ((forget₂ (FDRep k C₂) (Rep k C₂)).map f))
  map_id X := by
    apply (forget₂ (FDRep k H) (Rep k H)).map_injective
    change (Rep.coindFunctor k diagonal).map
      ((forget₂ (FDRep k C₂) (Rep k C₂)).map (𝟙 X)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    apply (forget₂ (FDRep k H) (Rep k H)).map_injective
    change (Rep.coindFunctor k diagonal).map
      ((forget₂ (FDRep k C₂) (Rep k C₂)).map (f ≫ g)) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl

/-- Forgetting finite generation recovers the genuine coinduction functor. -/
def finiteRForgetIso : finiteR k ⋙ forget₂ (FDRep k H) (Rep k H) ≅
    forget₂ (FDRep k C₂) (Rep k C₂) ⋙ Rep.coindFunctor k diagonal :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext f; rfl)

/-- Actual diagonal restriction and coinduction are adjoint on finite representations. -/
def finiteDiagonalAdjunction : finiteT k ⊣ finiteR k :=
  (Rep.resCoindAdjunction k diagonal).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (forget₂ (FDRep k H) (Rep k H)))
    (Functor.FullyFaithful.ofFullyFaithful (forget₂ (FDRep k C₂) (Rep k C₂)))
    (eqToIso (by rfl)) (finiteRForgetIso k)

/-- The unit's actual finite coinduced object is the diagonal-coset representation. -/
def finiteCanonicalAIso : (finiteR k).obj (𝟙_ (FDRep k C₂)) ≅ finiteA k :=
  (forget₂ (FDRep k H) (Rep k H)).preimageIso (canonicalAIso k)

/-- The finite regular representation is projective by full faithful forgetting. -/
instance finiteRegular_projective : Projective (finiteRegular k) :=
  (forget₂ (FDRep k C₂) (Rep k C₂)).projective_of_map_projective
    (show Projective (regular k) from inferInstance)

/-- The finite exterior regular representation is projective by full faithful forgetting. -/
instance finiteExteriorRegular_projective :
    Projective (FDRep.of (Representation.leftRegular k H)) :=
  (forget₂ (FDRep k H) (Rep k H)).projective_of_map_projective
    (show Projective (Rep.leftRegular k H) from Rep.leftRegular_projective)

/-- The rank is computed from the genuine regular exterior representation, not its
underlying vector space with an arbitrary action. -/
theorem regularExterior_homRank : Module.finrank k (Rep.leftRegular k H ⟶ A k) = 2 := by
  rw [(Rep.leftRegularHomEquiv (A k)).finrank_eq]
  change Module.finrank k (C₂ → k) = 2
  simp [C₂, ZMod.card]

/-- The invariant constant subrepresentation gives the first composition factor. -/
def constants : (Representation.trivial k H k).IntertwiningMap (cosetFunctions k) where
  toFun c := fun _ ↦ c
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  isIntertwining' g := by ext c; rfl

/-- The augmentation of the regular representation is an equivariant map. -/
def augmentation : (regularFunctions k).IntertwiningMap (Representation.trivial k C₂ k) where
  toFun v := v 1 + v generator
  map_add' := by intros; simp only [Pi.add_apply]; abel
  map_smul' := by intros; simp only [Pi.smul_apply, smul_add, RingHom.id_apply]
  isIntertwining' g := by
    ext v
    rcases twoElements g with rfl | rfl
    · simp [regularFunctions]
    · simp [regularFunctions, generator_inv, generator_sq, add_comm]

/-- The same augmentation descends along the diagonal-coset quotient action. -/
def cosetAugmentation : (cosetFunctions k).IntertwiningMap (Representation.trivial k H k) where
  toLinearMap := (augmentation k).toLinearMap
  isIntertwining' g := (augmentation k).isIntertwining' (quotient g)

/-- The finite regular augmentation is the original actual intertwiner. -/
def finiteAugmentation : finiteRegular k ⟶ 𝟙_ (FDRep k C₂) :=
  FDRep.forget₂HomLinearEquiv _ _ (Rep.ofHom (augmentation k))

variable [CharP k 2]

theorem augmentation_kernel (v : C₂ → k) : augmentation k v = 0 ↔
    ∃ c : k, v = fun _ ↦ c := by
  constructor
  · intro h
    refine ⟨v 1, ?_⟩
    funext x
    rcases twoElements x with rfl | rfl
    · rfl
    · apply add_left_cancel (a := v 1)
      exact h.trans (CharTwo.add_self_eq_zero (v 1)).symm
  · rintro ⟨c, rfl⟩
    exact CharTwo.add_self_eq_zero c

omit [CharP k 2] in
theorem augmentation_surjective : Function.Surjective (augmentation k) := by
  intro c
  refine ⟨fun x ↦ if x = 1 then c else 0, ?_⟩
  change (if (1 : C₂) = 1 then c else 0) +
    (if generator = 1 then c else 0) = c
  have h : generator ≠ 1 := by decide
  simp [h]

/-- The regular augmentation has no equivariant section in characteristic two. -/
theorem augmentation_nonsplit
    (σ : (Representation.trivial k C₂ k).IntertwiningMap (regularFunctions k)) :
    (augmentation k).comp σ ≠ Representation.IntertwiningMap.id _ := by
  intro h
  have invariant := congrArg (fun f : k →ₗ[k] (C₂ → k) ↦ f 1 1)
    (σ.isIntertwining' generator)
  have he : σ 1 1 = σ 1 generator := by
    simpa [regularFunctions, generator_inv] using invariant
  have hs := congrArg (fun f ↦ f (1 : k)) h
  change σ 1 1 + σ 1 generator = 1 at hs
  rw [he, CharTwo.add_self_eq_zero] at hs
  exact zero_ne_one hs

/-- Essentiality of the regular augmentation: any actual representation map whose
augmentation is surjective is itself surjective. This is the cover property. -/
theorem augmentation_essential {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k C₂ V) (f : ρ.IntertwiningMap (regularFunctions k))
    (hf : Function.Surjective ((augmentation k).comp f)) : Function.Surjective f := by
  obtain ⟨w, hw⟩ := hf 1
  change f w 1 + f w generator = 1 at hw
  have hc : f w 1 * f w generator + f w 1 * f w generator = 0 := CharTwo.add_self_eq_zero _
  have hd : f w 1 * f w 1 + f w generator * f w generator = 1 := by
    calc
      _ = (f w 1 + f w generator) * (f w 1 + f w generator) -
        (f w 1 * f w generator + f w 1 * f w generator) := by ring
      _ = 1 := by rw [hw, hc]; ring
  intro y
  let a := y 1 * f w 1 + y generator * f w generator
  let b := y 1 * f w generator + y generator * f w 1
  refine ⟨a • w + b • ρ generator w, ?_⟩
  have hg : f (ρ generator w) = regularFunctions k generator (f w) :=
    LinearMap.congr_fun (f.isIntertwining' generator) w
  ext x
  rw [map_add, map_smul, map_smul, hg]
  rcases twoElements x with rfl | rfl
  · change a * f w 1 + b * f w generator = y 1
    calc
      _ = y 1 * (f w 1 * f w 1 + f w generator * f w generator) +
        y generator * (f w 1 * f w generator + f w 1 * f w generator) := by dsimp [a, b]; ring
      _ = y 1 := by rw [hd, hc]; ring
  · change a * f w generator + b * f w 1 = y generator
    calc
      _ = y generator * (f w 1 * f w 1 + f w generator * f w generator) +
        y 1 * (f w 1 * f w generator + f w 1 * f w generator) := by dsimp [a, b]; ring
      _ = y generator := by rw [hd, hc]; ring

/-- The nonsplit augmentation is an essential epimorphism from a projective object. -/
theorem augmentation_isEssentialEpi : TauCeti.IsEssentialEpi
    (Rep.ofHom (augmentation k) : regular k ⟶ Rep.trivial k C₂ k) where
  epi := (Rep.epi_iff_surjective _).mpr (augmentation_surjective k)
  epi_of_epi_comp f hf := by
    rw [Rep.epi_iff_surjective] at hf ⊢
    exact augmentation_essential k _ f.hom hf

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The generator minus the identity is a genuine equivariant endomorphism. -/
def generatorDifference (ρ : Representation k C₂ V) : ρ.IntertwiningMap ρ where
  toLinearMap := ρ generator - LinearMap.id
  isIntertwining' g := by
    ext v
    change ρ generator (ρ g v) - ρ g v = ρ g (ρ generator v - v)
    rw [map_sub]
    congr 1
    change (ρ generator * ρ g) v = (ρ g * ρ generator) v
    rw [← map_mul, ← map_mul, mul_comm]

theorem generatorDifference_sq (ρ : Representation k C₂ V) (v : V) :
    generatorDifference k ρ (generatorDifference k ρ v) = 0 := by
  change ρ generator (ρ generator v - v) - (ρ generator v - v) = 0
  rw [map_sub]
  have hh : ρ generator (ρ generator v) = v := by
    change (ρ generator * ρ generator) v = v
    rw [← map_mul, generator_sq, map_one]
    rfl
  rw [hh]
  calc
    v - ρ generator v - (ρ generator v - v) =
      (v + v) - (ρ generator v + ρ generator v) := by abel
    _ = 0 := by
      rw [← two_smul k v, ← two_smul k (ρ generator v), CharTwo.two_eq_zero]
      simp only [zero_smul, sub_self]

/-- Every irreducible characteristic-two C₂ representation has trivial action. -/
theorem irreducible_trivial (ρ : Representation k C₂ V) [Representation.IsIrreducible ρ]
    (g : C₂) (v : V) : ρ g v = v := by
  have hn : generatorDifference k ρ = 0 := by
    rcases Representation.IsIrreducible.injective_or_eq_zero (generatorDifference k ρ) with h | h
    · ext w
      apply h
      change generatorDifference k ρ (generatorDifference k ρ w) = generatorDifference k ρ 0
      rw [generatorDifference_sq, map_zero]
    · exact h
  rcases twoElements g with rfl | rfl
  · rw [map_one]; rfl
  · have h := congrArg (fun f : ρ.IntertwiningMap ρ ↦ f v) hn
    exact sub_eq_zero.mp h

/-- Every irreducible characteristic-two C₂ representation is simple over the field,
because every vector subspace is stable under its now trivial action. -/
theorem irreducible_simpleModule (ρ : Representation k C₂ V) [Representation.IsIrreducible ρ] :
    IsSimpleModule k V := by
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra k C₂) _
  let : Nontrivial V := Function.Injective.nontrivial ρ.asModuleEquiv.injective
  rw [isSimpleModule_iff]
  refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := ?_ }
  intro N
  let U : Subrepresentation ρ := ⟨N, fun g v hv ↦ by rw [irreducible_trivial k ρ]; exact hv⟩
  rcases eq_bot_or_eq_top U with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

section UniqueSimple

variable {W : Type} [AddCommGroup W] [Module k W]

/-- Every actual finite-dimensional simple C₂ representation is isomorphic to the
trivial one. The characteristic-two action calculation fixes the unique simple. -/
def irreducibleIsoTrivial (ρ : Representation k C₂ W) [Representation.IsIrreducible ρ] :
    Rep.of ρ ≅ Rep.trivial k C₂ k := by
  let : IsSimpleModule k W := irreducible_simpleModule k ρ
  let e : W ≃ₗ[k] k := LinearEquiv.ofFinrankEq W k
    ((isSimpleModule_iff_finrank_eq_one.mp inferInstance).trans (CommSemiring.finrank_self k).symm)
  exact Rep.mkIso <| Representation.Equiv.mk e fun g ↦ by
    apply LinearMap.ext
    intro v
    change e (ρ g v) = e v
    rw [irreducible_trivial k ρ]

end UniqueSimple

open scoped _root_.MonoidAlgebra

/-- The actual group-algebra augmentation of the exterior group. -/
def exteriorAugmentation : k[H] →ₐ[k] k := MonoidAlgebra.lift k k H 1

theorem exterior_square (x : k[H]) : x * x =
    MonoidAlgebra.single (1 : H) (exteriorAugmentation k x * exteriorAugmentation k x) := by
  let _ : CharP k[H] 2 := CharP.of_ringHom_of_ne_zero (algebraMap k k[H]) 2 (by decide)
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [exteriorAugmentation]
  | add x y hx hy =>
    have hc : x * y + x * y = 0 := CharTwo.add_self_eq_zero _
    have ha : exteriorAugmentation k x * exteriorAugmentation k y +
      exteriorAugmentation k x * exteriorAugmentation k y = 0 := CharTwo.add_self_eq_zero _
    calc
      (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by ring
      _ = MonoidAlgebra.single 1 (exteriorAugmentation k x * exteriorAugmentation k x +
        exteriorAugmentation k y * exteriorAugmentation k y) := by
          rw [hc, add_zero, hx, hy, MonoidAlgebra.single_add]
      _ = _ := by
        rw [map_add]
        congr 1
        calc
          _ = exteriorAugmentation k x * exteriorAugmentation k x +
            exteriorAugmentation k y * exteriorAugmentation k y +
            (exteriorAugmentation k x * exteriorAugmentation k y +
              exteriorAugmentation k x * exteriorAugmentation k y) := by rw [ha, add_zero]
          _ = _ := by ring
  | single g a =>
    have hg : g * g = 1 := by
      apply Prod.ext
      · calc
          g.1 * g.1 = g.1 * g.1⁻¹ := by rw [inverse_self]
          _ = 1 := mul_inv_cancel _
      · calc
          g.2 * g.2 = g.2 * g.2⁻¹ := by rw [inverse_self]
          _ = 1 := mul_inv_cancel _
    simp [MonoidAlgebra.single_mul_single, exteriorAugmentation, hg]

/-- An augmentation-one element in the exterior regular module generates it. -/
theorem exterior_map_surjective {N : Type*} [AddCommMonoid N] [Module k[H] N]
    (f : N →ₗ[k[H]] k[H]) (w : N) (hw : exteriorAugmentation k (f w) = 1) :
    Function.Surjective f := by
  have hs : f w * f w = 1 := by
    rw [exterior_square, hw, one_mul]
    rfl
  intro x
  refine ⟨x • (f w • w), ?_⟩
  rw [map_smul, map_smul]
  change x * (f w * f w) = x
  rw [hs, mul_one]

/-- The genuine exterior regular augmentation. -/
def exteriorAugmentationMap : Rep.leftRegular k H ⟶ Rep.trivial k H k :=
  Rep.leftRegularHom _ 1

omit [CharP k 2] in
theorem exteriorAugmentation_apply (x : k[H]) :
    (exteriorAugmentationMap k).hom x = exteriorAugmentation k x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    change (Rep.leftRegularHom (Rep.trivial k H k) 1).hom (MonoidAlgebra.single g a) = _
    rw [Rep.leftRegularHom_hom_single]
    simp [exteriorAugmentation, Representation.trivial]

/-- The actual exterior regular representation covers the exterior trivial simple. -/
theorem regularExterior_isEssentialEpi : TauCeti.IsEssentialEpi (exteriorAugmentationMap k) where
  epi := (Rep.epi_iff_surjective _).mpr fun c ↦
    ⟨MonoidAlgebra.single 1 c, by
      rw [exteriorAugmentation_apply]
      simp [exteriorAugmentation]⟩
  epi_of_epi_comp f hf := by
    rw [Rep.epi_iff_surjective] at hf ⊢
    let m := Representation.IntertwiningMap.equivLinearMapAsModule _ _ f.hom
    let e := Representation.ofMulActionSelfAsModuleEquiv (k := k) (G := H)
    let h := e.toLinearMap.comp m
    obtain ⟨w, hw⟩ := hf 1
    have hs : exteriorAugmentation k (h w) = 1 := by
      change (exteriorAugmentationMap k).hom (f.hom w) = 1 at hw
      rw [exteriorAugmentation_apply] at hw
      exact hw
    exact exterior_map_surjective k h w hs

/-- The trivial exterior representation, the simple composition factor. -/
abbrev trivialH := Representation.trivial k H k

instance : IsNoetherian k[H] (cosetFunctions k).asModule := isNoetherian_of_tower k inferInstance

instance : IsArtinian k[H] (cosetFunctions k).asModule := isArtinian_of_tower k inferInstance

instance : IsNoetherian k[H] (trivialH k).asModule := isNoetherian_of_tower k inferInstance

instance : IsArtinian k[H] (trivialH k).asModule := isArtinian_of_tower k inferInstance

instance : IsSimpleModule k[H] (trivialH k).asModule := by
  let : IsSimpleModule k (trivialH k).asModule :=
    IsSimpleModule.congr (Representation.asModuleEquiv (trivialH k))
  let : Nontrivial (trivialH k).asModule := IsSimpleModule.nontrivial k _
  rw [isSimpleModule_iff]
  refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := ?_ }
  intro N
  rcases eq_bot_or_eq_top (N.restrictScalars k) with h | h
  · exact Or.inl ((Submodule.restrictScalars_injective k k[H] _).eq_iff.mp h)
  · exact Or.inr ((Submodule.restrictScalars_injective k k[H] _).eq_iff.mp h)

/-- The actual diagonal-coset representation has two trivial composition factors,
computed with the landed finite-length Jordan–Hölder multiplicity. -/
theorem cosetFunctions_twoFactors :
    TauCeti.jordanHolderMultiplicity k[H] (cosetFunctions k).asModule
      (trivialH k).asModule = 2 := by
  let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (constants k)
  let g := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (cosetAugmentation k)
  have hf : Function.Injective f := by
    intro a b h
    exact congrFun h 1
  have hg : Function.Surjective g := augmentation_surjective k
  have hex : Function.Exact f g := by
    intro v
    change augmentation k v = 0 ↔ ∃ c, (fun _ ↦ c) = v
    constructor
    · intro h
      obtain ⟨c, hc⟩ := (augmentation_kernel k v).mp h
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩
      exact (augmentation_kernel k v).mpr ⟨c, hc.symm⟩
  rw [TauCeti.jordanHolderMultiplicity_eq_add_of_exact f g hf hg hex,
    TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
      (LinearEquiv.refl _ _)]

theorem cosetFunctions_rank_eq_multiplicity :
    Module.finrank k (Rep.leftRegular k H ⟶ A k) =
      TauCeti.jordanHolderMultiplicity k[H] (cosetFunctions k).asModule (trivialH k).asModule := by
  rw [regularExterior_homRank, cosetFunctions_twoFactors]

/-- The actual cyclic group is a 2-group. -/
theorem cyclic_isPGroup : IsPGroup 2 C₂ := by
  intro g
  refine ⟨1, ?_⟩
  simp only [pow_one, pow_two]
  calc
    g * g = g * g⁻¹ := by rw [inverse_self]
    _ = 1 := mul_inv_cancel g

/-- The actual exterior group is a 2-group. -/
theorem exterior_isPGroup : IsPGroup 2 H := by
  intro g
  refine ⟨1, ?_⟩
  simp only [pow_one, pow_two]
  apply Prod.ext
  · calc
      g.1 * g.1 = g.1 * g.1⁻¹ := by rw [inverse_self]
      _ = 1 := mul_inv_cancel g.1
  · calc
      g.2 * g.2 = g.2 * g.2⁻¹ := by rw [inverse_self]
      _ = 1 := mul_inv_cancel g.2

private def finitePGroupK0Equiv (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) : AbelianK0 (FDRep k G) ≃+ ℤ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (AbelianK0.toExactK0 (FDRep k G)).trans
    ((ExactK0.mapEquiv (TauCeti.fdRepEquivalence k G)
      (TauCeti.isConflationExact_fdRepEquivalence_functor k G)
      (TauCeti.isConflationExact_fdRepEquivalence_inverse k G)).trans
        (TauCeti.pGroupFinrankK0Equiv 2 hG).toAddEquiv)

private theorem finitePGroupK0Equiv_of (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (X : FDRep k G) :
    finitePGroupK0Equiv k G hG (AbelianK0.of X) = (Module.finrank k X : ℤ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change TauCeti.pGroupFinrankK0Equiv 2 hG
    (ExactK0.mapEquiv (TauCeti.fdRepEquivalence k G)
      (TauCeti.isConflationExact_fdRepEquivalence_functor k G)
      (TauCeti.isConflationExact_fdRepEquivalence_inverse k G)
        ((AbelianK0.toExactK0 (FDRep k G)) (AbelianK0.of X))) = _
  rw [AbelianK0.toExactK0_of, ExactK0.mapEquiv_of,
    TauCeti.pGroupFinrankK0Equiv_apply, TauCeti.finrankK0_of,
    TauCeti.fdRepEquivalence_functor_obj_obj]
  exact_mod_cast _root_.Representation.finrank_moduleCat_asModule X.ρ

/-- Actual classes of finite 2-group representations are their dimensions times the unit.
The relation is in exact abelian K₀ and includes nonsplit representations. -/
theorem finiteClass_eq_dimension (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (X : FDRep k G) :
    (AbelianK0.of X : AbelianK0 (FDRep k G)) =
      (Module.finrank k X : ℤ) • AbelianK0.of (𝟙_ (FDRep k G)) := by
  apply (finitePGroupK0Equiv k G hG).injective
  rw [map_zsmul, finitePGroupK0Equiv_of, finitePGroupK0Equiv_of]
  change (Module.finrank k X : ℤ) =
    (Module.finrank k X : ℤ) • (Module.finrank k k : ℤ)
  simp

/-- The dimension character on the actual finite representation category. -/
def finiteDimensionCharacter (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) : AbelianK0 (FDRep k G) →+ ℝ :=
  (Int.castRingHom ℝ).toAddMonoidHom.comp
    (finitePGroupK0Equiv k G hG).toAddMonoidHom

/-- Dimension evaluates on genuine objects, rather than an assumed basis law. -/
theorem finiteDimensionCharacter_of (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (X : FDRep k G) :
    finiteDimensionCharacter k G hG (AbelianK0.of X) = Module.finrank k X := by
  change ((finitePGroupK0Equiv k G hG (AbelianK0.of X) : ℤ) : ℝ) = _
  rw [finitePGroupK0Equiv_of]
  simp

/-- Unitality excludes the zero character and uniquely fixes the actual character. -/
theorem finiteDimensionCharacter_unique (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (χ : AbelianK0 (FDRep k G) →+ ℝ)
    (hχ : χ (AbelianK0.of (𝟙_ (FDRep k G))) = 1) :
    χ = finiteDimensionCharacter k G hG := by
  apply AbelianK0.hom_ext
  intro X
  calc
    χ (AbelianK0.of X) =
        χ ((Module.finrank k X : ℤ) • AbelianK0.of (𝟙_ (FDRep k G))) :=
      congrArg χ (finiteClass_eq_dimension k G hG X)
    _ = (Module.finrank k X : ℝ) := by rw [map_zsmul, hχ]; simp
    _ = finiteDimensionCharacter k G hG (AbelianK0.of X) :=
      (finiteDimensionCharacter_of k G hG X).symm

/-- Every finite representation has the actual ascending chain condition. -/
instance finite_isNoetherianObject (G : Type) [Monoid G] (X : FDRep k G) :
    IsNoetherianObject X := by
  let F := Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have : IsNoetherian k (F.obj X) := inferInstanceAs (IsNoetherian k X)
  exact F.isNoetherianObject_of_obj X

/-- The nonsplit augmentation is an essential epimorphism in the finite category. -/
theorem finiteAugmentation_isEssentialEpi : TauCeti.IsEssentialEpi (finiteAugmentation k) where
  epi := by
    let F := forget₂ (FDRep k C₂) (Rep k C₂)
    have : Epi (F.map (finiteAugmentation k)) := (augmentation_isEssentialEpi k).epi
    exact F.epi_of_epi_map this
  epi_of_epi_comp f hf := by
    let F := forget₂ (FDRep k C₂) (Rep k C₂)
    have := hf
    have : Epi (F.map f) := (augmentation_isEssentialEpi k).epi_of_epi_comp
      (F.map f) (by
        change Epi (F.map f ≫ F.map (finiteAugmentation k))
        rw [← CategoryTheory.Functor.map_comp]
        exact F.map_epi _)
    exact F.epi_of_epi_map this

/-- The finite augmentation exhibits an actual projective cover of the tensor unit. -/
theorem finiteUnit_hasProjectiveCover :
    TauCeti.HasProjectiveCover (𝟙_ (FDRep k C₂)) := by
  rw [TauCeti.hasProjectiveCover_iff]
  exact ⟨finiteRegular k, finiteAugmentation k, inferInstance, finiteAugmentation_isEssentialEpi k⟩

/-- The exterior regular augmentation is a morphism in the finite category. -/
def finiteExteriorAugmentation : FDRep.of (Representation.leftRegular k H) ⟶
    𝟙_ (FDRep k H) := FDRep.forget₂HomLinearEquiv _ _ (exteriorAugmentationMap k)

/-- The exterior cover is essential in the actual finite category. -/
theorem finiteExteriorAugmentation_isEssentialEpi :
    TauCeti.IsEssentialEpi (finiteExteriorAugmentation k) where
  epi := by
    let F := forget₂ (FDRep k H) (Rep k H)
    have : Epi (F.map (finiteExteriorAugmentation k)) := (regularExterior_isEssentialEpi k).epi
    exact F.epi_of_epi_map this
  epi_of_epi_comp f hf := by
    let F := forget₂ (FDRep k H) (Rep k H)
    have := hf
    have : Epi (F.map f) := (regularExterior_isEssentialEpi k).epi_of_epi_comp
      (F.map f) (by
        change Epi (F.map f ≫ F.map (finiteExteriorAugmentation k))
        rw [← CategoryTheory.Functor.map_comp]
        exact F.map_epi _)
    exact F.epi_of_epi_map this

/-- The exterior unit has its actual finite projective cover. -/
theorem finiteExteriorUnit_hasProjectiveCover :
    TauCeti.HasProjectiveCover (𝟙_ (FDRep k H)) := by
  rw [TauCeti.hasProjectiveCover_iff]
  exact ⟨FDRep.of (Representation.leftRegular k H), finiteExteriorAugmentation k,
    inferInstance, finiteExteriorAugmentation_isEssentialEpi k⟩

omit [CharP k 2] in
/-- The exterior-cover Hom rank is computed in the finite category. -/
theorem finiteRegularExterior_homRank :
    Module.finrank k (FDRep.of (Representation.leftRegular k H) ⟶ finiteA k) = 2 := by
  rw [← (FDRep.forget₂HomLinearEquiv
    (FDRep.of (Representation.leftRegular k H)) (finiteA k)).finrank_eq]
  exact regularExterior_homRank k

/-- Every simple in a finite 2-group representation category is its actual tensor unit. -/
theorem finitePGroupSimpleIsoUnit (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (X : FDRep k G) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FDRep k G)) := by
  have := FDRep.isIrreducible_of_simple X
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := TauCeti.nonempty_linearEquiv_trivial_of_isPGroup
    (k := k) 2 hG (_root_.Representation.asModule X.ρ)
  exact ⟨TauCeti.fdRepIsoOfAsModuleLinearEquiv e⟩

/-- The actual finite simple basis is computed with categorical Jordan–Hölder multiplicities.
Nonsplit representations are included because the argument follows a composition series. -/
theorem finiteClass_eq_jordanHolderUnit (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (X : FDRep k G) :
    (AbelianK0.of X : AbelianK0 (FDRep k G)) =
      CategoryTheory.jordanHolderMultiplicity X (𝟙_ (FDRep k G)) •
        AbelianK0.of (𝟙_ (FDRep k G)) := by
  classical
  obtain ⟨s, hb, ht⟩ :=
    CategoryTheory.exists_compositionSeries_of_isNoetherianObject_isArtinianObject X
  have hf (i : Fin s.length) :
      Subobject.IsCompositionFactorAt s i (𝟙_ (FDRep k G)) := by
    rw [Subobject.isCompositionFactorAt_iff]
    have := Subobject.simple_cokernel_step s i
    exact finitePGroupSimpleIsoUnit k G hG _
  have hstep (i : Fin s.length) :
      (AbelianK0.of (s i.succ : FDRep k G) : AbelianK0 (FDRep k G)) =
        AbelianK0.of (s i.castSucc : FDRep k G) + AbelianK0.of (𝟙_ (FDRep k G)) := by
    rw [AbelianK0.of_eq_add_of_cokernel
      (Subobject.ofLE (s i.castSucc) (s i.succ) (s.step i).le)]
    exact congrArg (AbelianK0.of (s i.castSucc : FDRep k G) + ·)
      (AbelianK0.of_congr (Classical.choice (Subobject.isCompositionFactorAt_iff.mp (hf i))))
  have hchain (j : Fin (s.length + 1)) :
      (AbelianK0.of (s j : FDRep k G) : AbelianK0 (FDRep k G)) =
        (j.val : ℤ) • AbelianK0.of (𝟙_ (FDRep k G)) := by
    induction j using Fin.induction with
    | zero =>
        have h0 : s 0 = ⊥ := (RelSeries.apply_zero s).trans hb
        rw [h0, AbelianK0.of_congr Subobject.botCoeIsoZero, AbelianK0.of_zero]
        simp
    | succ i hi =>
        rw [hstep i, hi]
        simp [Nat.cast_add, add_zsmul]
  have hm : CategoryTheory.jordanHolderMultiplicity X (𝟙_ (FDRep k G)) = s.length := by
    rw [← Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity s hb ht,
      Subobject.compositionMultiplicity_eq_sum_ite]
    simp [hf]
  calc
    (AbelianK0.of X : AbelianK0 (FDRep k G)) =
        AbelianK0.of ((⊤ : Subobject X) : FDRep k G) :=
      AbelianK0.of_congr (asIso (⊤ : Subobject X).arrow).symm
    _ = AbelianK0.of (s.last : FDRep k G) :=
      congrArg (fun Y : Subobject X ↦ AbelianK0.of (Y : FDRep k G)) ht.symm
    _ = (s.length : ℤ) • AbelianK0.of (𝟙_ (FDRep k G)) := hchain (Fin.last s.length)
    _ = CategoryTheory.jordanHolderMultiplicity X (𝟙_ (FDRep k G)) •
        AbelianK0.of (𝟙_ (FDRep k G)) := by rw [hm, natCast_zsmul]

private def finiteRegularIso : FDRep.of (Representation.leftRegular k C₂) ≅ finiteRegular k :=
  (forget₂ (FDRep k C₂) (Rep k C₂)).preimageIso (regularIso k)

private def finiteExteriorPureIso :
    (finiteT k).obj (FDRep.of (Representation.leftRegular k H)) ≅
      finiteRegular k ⊗ finiteRegular k :=
  ((MonoidAlgebra.tensorEquiv k : k[C₂] ⊗[k] k[C₂] ≃ₗ[k] k[H]).symm.toFDRepIso
    (fun g z ↦ by
      change (MonoidAlgebra.tensorEquiv k).symm
        (Representation.leftRegular k H (diagonal g) z) =
          TensorProduct.map (Representation.leftRegular k C₂ g)
            (Representation.leftRegular k C₂ g) ((MonoidAlgebra.tensorEquiv k).symm z)
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single p a =>
          simp [Representation.ofMulAction_single,
            MonoidAlgebra.tensorEquiv_symm_single_eq_single_one_tmul, TensorProduct.map_tmul,
            diagonal])) ≪≫ tensorIso (finiteRegularIso k) (finiteRegularIso k)

private abbrev finiteModuleModel (G : Type) [Monoid G] : FDRep k G ⥤ ModuleCat k[G] :=
  forget₂ (FDRep k G) (Rep k G) ⋙ Rep.toModuleMonoidAlgebra

private instance finiteModuleModel_additive (G : Type) [Monoid G] :
    (finiteModuleModel k G).Additive where
  map_add := by intros; rfl

private instance finiteModuleModel_linear (G : Type) [Monoid G] :
    (finiteModuleModel k G).Linear k where
  map_smul {X Y} f r := by
    ext x
    change r • f.hom.hom.hom x =
      Representation.asAlgebraHom Y.ρ (algebraMap k k[G] r) (f.hom.hom.hom x)
    rw [(Representation.asAlgebraHom Y.ρ).commutes]
    rfl

private instance finiteModuleModel_noetherian (G : Type) [Monoid G] (X : FDRep k G) :
    IsNoetherian k[G] ((finiteModuleModel k G).obj X) := by
  change IsNoetherian k[G] (_root_.Representation.asModule X.ρ)
  infer_instance

private instance finiteModuleModel_artinian (G : Type) [Monoid G] (X : FDRep k G) :
    IsArtinian k[G] ((finiteModuleModel k G).obj X) := by
  change IsArtinian k[G] (_root_.Representation.asModule X.ρ)
  infer_instance

private instance finiteModuleModel_finite (G : Type) [Group G] [Finite G] (X : FDRep k G) :
    Module.Finite k ((finiteModuleModel k G).obj X) := by
  have : Module.Finite k[G] ((finiteModuleModel k G).obj X) := by
    change Module.Finite k[G] (_root_.Representation.asModule X.ρ)
    infer_instance
  exact Module.Finite.trans k[G] _

omit [CharP k 2] in
private theorem moduleCover_of_rep {G : Type} [Group G] {P S : Rep k G}
    [Projective P] (π : P ⟶ S) (hπ : TauCeti.IsEssentialEpi π) :
    TauCeti.IsProjectiveCover (Rep.toModuleMonoidAlgebra.map π).hom := by
  let F := Rep.toModuleMonoidAlgebra (k := k) (G := G)
  have : Module.Projective k[G] (F.obj P) := (Rep.projective_iff_moduleProjective P).mp
    inferInstance
  have h : TauCeti.IsEssentialEpi (F.map π) := (F.isEssentialEpi_map_iff π).mpr hπ
  apply (TauCeti.isProjectiveCover_iff_forall_surjective
    ((ModuleCat.epi_iff_surjective _).mp h.epi)).mpr
  intro N _ _ f hf
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup k[G]
  let m : ModuleCat.of k[G] N ⟶ F.obj P := ModuleCat.ofHom f
  have hc : Epi (m ≫ F.map π) := (ModuleCat.epi_iff_surjective _).mpr hf
  exact (ModuleCat.epi_iff_surjective _).mp (h.epi_of_epi_comp m hc)

private theorem finiteCyclicModuleCover : TauCeti.IsProjectiveCover
    ((finiteModuleModel k C₂).map (finiteAugmentation k)).hom :=
  moduleCover_of_rep k (Rep.ofHom (augmentation k)) (augmentation_isEssentialEpi k)

private theorem finiteExteriorModuleCover : TauCeti.IsProjectiveCover
    ((finiteModuleModel k H).map (finiteExteriorAugmentation k)).hom :=
  moduleCover_of_rep k (exteriorAugmentationMap k) (regularExterior_isEssentialEpi k)

omit [CharP k 2] in
private theorem trivialModule_simple (G : Type) [Group G] :
    IsSimpleModule k[G] (Representation.trivial k G k).asModule := by
  have : IsSimpleModule k (Representation.trivial k G k).asModule :=
    IsSimpleModule.congr (Representation.asModuleEquiv (Representation.trivial k G k))
  have : Nontrivial (Representation.trivial k G k).asModule := IsSimpleModule.nontrivial k _
  rw [isSimpleModule_iff]
  refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := ?_ }
  intro N
  rcases eq_bot_or_eq_top (N.restrictScalars k) with h | h
  · exact Or.inl ((Submodule.restrictScalars_injective k k[G] _).eq_iff.mp h)
  · exact Or.inr ((Submodule.restrictScalars_injective k k[G] _).eq_iff.mp h)

private theorem moduleMultiplicity_eq_dimension (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (X : FDRep k G) :
    TauCeti.jordanHolderMultiplicity k[G] ((finiteModuleModel k G).obj X)
      ((finiteModuleModel k G).obj (𝟙_ (FDRep k G))) = Module.finrank k X := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  let S := FGModuleCat.of k[G] (Representation.trivial k G k).asModule
  have : IsSimpleModule k[G] S := trivialModule_simple k G
  let M := (TauCeti.fdRepEquivalence k G).functor.obj X
  have h := congrArg (TauCeti.jordanHolderCoordinate k[G] S)
    (TauCeti.eq_finrankK0_smul_trivial_of_isPGroup 2 hG (ExactK0.of M))
  rw [map_zsmul, TauCeti.jordanHolderCoordinate_of, TauCeti.jordanHolderCoordinate_of] at h
  rw [TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
    (LinearEquiv.refl _ _), smul_eq_mul, Int.natCast_one, mul_one, TauCeti.finrankK0_of] at h
  have hm : Module.finrank k M.obj = Module.finrank k X := by
    rw [TauCeti.fdRepEquivalence_functor_obj_obj]
    exact Representation.finrank_moduleCat_asModule X.ρ
  rw [hm] at h
  have hn : TauCeti.jordanHolderMultiplicity k[G] M.obj S.obj = Module.finrank k X := by
    exact_mod_cast h
  let e : M.obj ≅ (finiteModuleModel k G).obj X :=
    eqToIso (TauCeti.fdRepEquivalence_functor_obj_obj k G X)
  exact (TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv e.toLinearEquiv S.obj).symm.trans hn

private theorem categoricalMultiplicity_eq_dimension (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (X : FDRep k G) :
    CategoryTheory.jordanHolderMultiplicity X (𝟙_ (FDRep k G)) = Module.finrank k X := by
  have h := congrArg (finiteDimensionCharacter k G hG) (finiteClass_eq_jordanHolderUnit k G hG X)
  rw [map_nsmul, finiteDimensionCharacter_of, finiteDimensionCharacter_of] at h
  change (Module.finrank k X : ℝ) =
    CategoryTheory.jordanHolderMultiplicity X (𝟙_ (FDRep k G)) • (Module.finrank k k : ℝ) at h
  simpa using (show (CategoryTheory.jordanHolderMultiplicity X (𝟙_ (FDRep k G)) : ℝ) =
    Module.finrank k X from by simpa using h.symm)

private theorem finiteMultiplicity_realization (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) (X : FDRep k G) :
    CategoryTheory.jordanHolderMultiplicity X (𝟙_ (FDRep k G)) =
      TauCeti.jordanHolderMultiplicity k[G] ((finiteModuleModel k G).obj X)
        ((finiteModuleModel k G).obj (𝟙_ (FDRep k G))) :=
  (categoricalMultiplicity_eq_dimension k G hG X).trans
    (moduleMultiplicity_eq_dimension k G hG X).symm

private theorem finiteCharacter_unit (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 2 G) :
    finiteDimensionCharacter k G hG (AbelianK0.of (𝟙_ (FDRep k G))) = 1 := by
  rw [finiteDimensionCharacter_of]
  change (Module.finrank k k : ℝ) = 1
  simp

private theorem finiteCharacter_regular : finiteDimensionCharacter k C₂ cyclic_isPGroup
    (AbelianK0.of (finiteRegular k)) = 2 := by
  rw [finiteDimensionCharacter_of]
  change (Module.finrank k (C₂ → k) : ℝ) = 2
  simp [C₂, ZMod.card]

private theorem finiteCharacter_dual_regular : finiteDimensionCharacter k C₂ cyclic_isPGroup
    (AbelianK0.of ((finiteRegular k)ᘁ : FDRep k C₂)) =
      finiteDimensionCharacter k C₂ cyclic_isPGroup (AbelianK0.of (finiteRegular k)) := by
  rw [finiteDimensionCharacter_of, finiteDimensionCharacter_of]
  change (Module.finrank k (Module.Dual k (finiteRegular k)) : ℝ) =
    Module.finrank k (finiteRegular k)
  rw [Subspace.dual_finrank_eq]

/-- The genuine finite characteristic-two witness applies the general cover calculation.
All characters, categorical composition expansions and module-cover laws are discharged. -/
theorem finiteCanonicalAlgebra_dimension [IsAlgClosed k] :
    finiteDimensionCharacter k H exterior_isPGroup
      (AbelianK0.of ((finiteR k).obj (𝟙_ (FDRep k C₂)))) = 2 := by
  classical
  have : IsSimpleModule k[C₂] ((finiteModuleModel k C₂).obj (𝟙_ (FDRep k C₂))) :=
    trivialModule_simple k C₂
  have : IsSimpleModule k[H] ((finiteModuleModel k H).obj (𝟙_ (FDRep k H))) :=
    trivialModule_simple k H
  have h := character_canonicalAlgebra_of_covers (k := k)
    (finiteModuleModel k C₂) (finiteModuleModel k H) (finiteT k) (finiteR k)
    (finiteDiagonalAdjunction k)
    (fun _ : Unit ↦ 𝟙_ (FDRep k C₂)) (fun _ : Unit ↦ finiteRegular k)
    (fun _ : Unit ↦ ((finiteRegular k)ᘁ : FDRep k C₂))
    (fun _ : Unit × Unit ↦ FDRep.of (Representation.leftRegular k H))
    (fun _ : Unit × Unit ↦ 𝟙_ (FDRep k H))
    (fun _ ↦ finiteAugmentation k) (fun _ ↦ finiteExteriorAugmentation k)
    (fun _ ↦ finiteCyclicModuleCover k) (fun _ ↦ finiteExteriorModuleCover k)
    (fun _ ↦ finiteExteriorPureIso k)
    (fun _ _ ↦ finiteMultiplicity_realization k C₂ cyclic_isPGroup _)
    (fun _ ↦ finiteMultiplicity_realization k H exterior_isPGroup _)
    (finiteDimensionCharacter k C₂ cyclic_isPGroup)
    (finiteDimensionCharacter k H exterior_isPGroup)
    (fun _ ↦ by
      simpa only [Fintype.sum_unique] using
        (finiteClass_eq_jordanHolderUnit k C₂ cyclic_isPGroup
          ((finiteRegular k)ᘁ : FDRep k C₂)))
    (by simpa using (finiteClass_eq_jordanHolderUnit k H exterior_isPGroup
      ((finiteR k).obj (𝟙_ (FDRep k C₂)))))
    (fun _ ↦ by simp only [finiteCharacter_unit, one_mul])
    (fun _ ↦ finiteCharacter_dual_regular k)
  simpa only [Fintype.sum_unique, finiteCharacter_unit, finiteCharacter_regular, one_mul] using h

end CharacteristicTwo

end TauCeti.CanonicalAlgebraDimension
