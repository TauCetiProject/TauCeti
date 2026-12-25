/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.PUnit
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Module.RingHom
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Functorial constructions on rings and finite products

A functorial construction `K` on rings that turns products `A × B` of two rings into products, and
the zero ring into a point, turns every finite product `Π i, R i` of rings into the product of the
`K (R i)`. In each case the comparison is given by the maps induced by the projections. This is
Mathlib's `CategoryTheory.Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal`, stated
for the concrete products of rings. The product formulas for the K-groups of rings use it to pass
from two rings to finite families.

## Main results

* `TauCeti.bijective_map_evalRingHom`: the statement above.
-/

public section

open CategoryTheory Limits RingCat

universe w u t

namespace TauCeti

/-- Let `K` be a functorial construction on rings, given by its values and its maps `map f`, such
that `K 0` is a point and the two projections identify `K (A × B)` with `K A × K B`. Then the
evaluations identify `K (Π i, R i)` with `Π i, K (R i)`, for every finite family of rings `R i`. -/
theorem bijective_map_evalRingHom {K : (A : Type (max w u)) → [Ring A] → Type t}
    (map : ∀ {A B : Type (max w u)} [Ring A] [Ring B], (A →+* B) → K A → K B)
    (map_id : ∀ (A : Type (max w u)) [Ring A] (x : K A), map (RingHom.id A) x = x)
    (map_comp : ∀ {A B C : Type (max w u)} [Ring A] [Ring B] [Ring C] (g : B →+* C) (f : A →+* B)
      (x : K A), map (g.comp f) x = map g (map f x))
    [Unique (K PUnit)]
    (hK : ∀ (A B : Type (max w u)) [Ring A] [Ring B],
      Function.Bijective fun x : K (A × B) ↦ (map (RingHom.fst A B) x, map (RingHom.snd A B) x))
    {ι : Type w} [Finite ι] (R : ι → Type (max w u)) [∀ i, Ring (R i)] :
    Function.Bijective fun (x : K (∀ i, R i)) i ↦ map (Pi.evalRingHom R i) x := by
  let F : RingCat.{max w u} ⥤ Type t :=
    { obj A := K A
      map f := ↾(map f.hom)
      map_id A := by ext x; exact map_id A x
      map_comp f g := by ext x; exact map_comp g.hom f.hom x }
  -- `F` preserves the terminal object, which is the zero ring.
  have hT : IsTerminal (of PUnit.{max w u + 1}) :=
    .ofUniqueHom (fun _ ↦ ofHom RingHom.smulOneHom) fun _ _ ↦
      hom_ext <| RingHom.ext fun _ ↦ Subsingleton.elim (α := PUnit) _ _
  have : PreservesLimit (Functor.empty RingCat.{max w u}) F :=
    preservesLimit_of_preserves_limit_cone hT <| (isLimitMapConeEmptyConeEquiv F _).symm <|
      (Types.isTerminalEquivUnique _).symm ‹Unique (K PUnit)›
  have := preservesLimitsOfShape_pempty_of_preservesTerminal F
  -- `F` preserves binary products, which are the products `A × B`.
  have (A B : RingCat.{max w u}) : PreservesLimit (pair A B) F := by
    have hc : IsLimit (BinaryFan.mk (P := of (A × B)) (ofHom (RingHom.fst A B))
        (ofHom (RingHom.snd A B))) :=
      BinaryFan.isLimitMk (fun s ↦ ofHom (s.fst.hom.prod s.snd.hom)) (fun _ ↦ by ext; simp)
        (fun _ ↦ by ext; simp) fun s m h₁ h₂ ↦ by
          ext x
          exacts [by simpa using congr($h₁ x), by simpa using congr($h₂ x)]
    let e := Equiv.ofBijective _ (hK A B)
    exact preservesLimit_of_preserves_limit_cone hc <| (isLimitMapConeBinaryFanEquiv F _ _).symm <|
      (Types.binaryProductLimit _ _).ofIsoLimit
        (BinaryFan.ext e.toIso (by ext; simp [e, F]) (by ext; simp [e, F])).symm
  have : PreservesLimitsOfShape (Discrete WalkingPair) F :=
    ⟨fun {K} ↦ preservesLimit_of_iso_diagram F (diagramIsoPair K).symm⟩
  -- Hence it preserves finite products, which are the products `Π i, R i`.
  have := PreservesFiniteProducts.of_preserves_binary_and_terminal F
  have hc : IsLimit (Fan.mk (of (∀ i, R i)) fun i ↦ ofHom (Pi.evalRingHom R i)) :=
    Fan.IsLimit.mk _ (fun s ↦ ofHom (RingHom.pi fun i ↦ (s.proj i).hom)) (fun _ _ ↦ by ext; simp)
      fun s m h ↦ by
        ext x
        exact funext fun i ↦ by simpa using congr($(h i) x)
  have h := (Types.isLimit_iff _).1 ⟨isLimitMapConeFanMkEquiv F _ _ (isLimitOfPreserves F hc)⟩
  -- A family of elements of the `K (R i)` is a section of the corresponding discrete diagram.
  refine (Function.bijective_iff_existsUnique _).2 fun y ↦ ?_
  obtain ⟨x, hx, huniq⟩ := h (fun i ↦ y i.as) fun {i j} f ↦ by
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id, types_id_apply]
  exact ⟨x, funext fun i ↦ hx ⟨i⟩, fun x' hx' ↦ huniq x' fun i ↦ congrFun hx' i.as⟩

end TauCeti
