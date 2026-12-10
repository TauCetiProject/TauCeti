/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SnakeLemma
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Exact.Ladder

/-!
# The six-term sequence of `lim` and `lim¹`

Let `0 → A → B → C → 0` be a sequence of towers of `R`-modules, given by morphisms of towers
`f : A ⟶ B` and `g : B ⟶ C` which are exact at every level, with `fₙ` injective and `gₙ`
surjective. Then the products of the terms form a short exact sequence commuting with the shift
maps, and the snake lemma gives an exact sequence

```text
0 → lim A → lim B → lim C → lim¹ A → lim¹ B → lim¹ C → 0.
```

This file constructs the connecting map `ModuleTower.connecting : lim C → lim¹ A`, characterizes
it by `ModuleTower.connecting_apply` (lift a compatible family `c` to a family `b` of `B`; its
shift comes from a family `a` of `A`, and the connecting map sends `c` to the class of `a`),
proves exactness at each of the six terms and the naturality of the connecting map in morphisms
of short exact sequences of towers. Each exactness statement only assumes the levelwise
injectivity, exactness and surjectivity it uses. As a consequence, `lim B → lim C` is surjective
whenever `lim¹ A` vanishes, for instance when the transitions of `A` are surjective
(`ModuleTower.subsingleton_limOne_of_surjective`), and `lim¹ B` vanishes whenever `lim¹ A` and
`lim¹ C` do.

This six-term sequence is the input to Milnor sequences for towers of complexes and to the long
exact sequences of derived limits of towers.

## Main declarations

* `TauCeti.ModuleTower.connecting`: the connecting map `lim C → lim¹ A`.
* `TauCeti.ModuleTower.exact_limMap`, `TauCeti.ModuleTower.exact_limMap_connecting`,
  `TauCeti.ModuleTower.exact_connecting_limOneMap`, `TauCeti.ModuleTower.exact_limOneMap`:
  exactness of the six-term sequence; exactness at the two ends is
  `TauCeti.ModuleTower.limMap_injective` and `TauCeti.ModuleTower.limOneMap_surjective`.
* `TauCeti.ModuleTower.connecting_naturality`: naturality of the connecting map.
* `TauCeti.ModuleTower.exact_lim_subtype_shift`: `lim A ↪ ∏ₙ Aₙ → ∏ₙ Aₙ` is exact, the input to
  the short exact sequence of a tower of complexes.
* `TauCeti.ModuleTower.limMap_surjective_of_subsingleton_limOne`: `lim B → lim C` is surjective
  when `lim¹ A = 0`.
* `TauCeti.ModuleTower.subsingleton_limOne_of_exact`: `lim¹ B = 0` when `lim¹ A = 0` and
  `lim¹ C = 0`.

## References

* [Stacks: More on Algebra, Lemma 15.88.1, Tag 07KW](https://stacks.math.columbia.edu/tag/07KW)
* [Stacks: Algebra, Lemma 10.86.4, Tag 0598](https://stacks.math.columbia.edu/tag/0598)
* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

public section

noncomputable section

namespace TauCeti

namespace ModuleTower

open CategoryTheory Opposite

universe v u

variable {R : Type u} [Ring R] {F G H : ModuleTower.{v} R} {f : F ⟶ G} {g : G ⟶ H}

section Product

/-- A levelwise exact pair of morphisms of towers is exact on products. -/
theorem exact_productMap (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom) :
    Function.Exact (productMap f) (productMap g) := by
  rw [coe_productMap, coe_productMap]
  exact Function.Exact.piMap hfg

/-- A levelwise exact pair of morphisms of towers composes to zero. -/
theorem comp_eq_zero_of_exact (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom) :
    f ≫ g = 0 := by
  ext n : 2
  exact ModuleCat.hom_ext (hfg (unop n)).linearMap_comp_eq_zero

/-- Every compatible family `c` of `C` lifts to a family `b` of `B` whose shift comes from `A`. -/
private theorem exists_lift (f : F ⟶ G) (g : G ⟶ H)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (g.app (op n)).hom) (c : H.lim) :
    ∃ b : G.Product, productMap g b = c ∧ ∃ a : F.Product, productMap f a = G.shift b := by
  obtain ⟨b, hb⟩ := productMap_surjective hg (c : H.Product)
  refine ⟨b, hb, (exact_productMap hfg (G.shift b)).1 ?_⟩
  rw [← shift_natural_apply, hb]
  exact LinearMap.mem_ker.1 (H.lim_eq_ker ▸ c.property)

end Product

section Lim

/-- Exactness of `lim A → lim B → lim C` for a levelwise exact sequence `0 → A → B → C`. -/
theorem exact_limMap (hf : ∀ n, Function.Injective (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom) :
    Function.Exact (limMap f) (limMap g) := by
  refine Function.Exact.of_comp_of_mem_range ?_ fun y hy ↦ ?_
  · rw [← LinearMap.coe_comp, LinearMap.coe_zero_iff, ← limMap_comp, comp_eq_zero_of_exact hfg,
      limMap_zero]
  obtain ⟨x, hx⟩ := (exact_productMap hfg (y : G.Product)).1
    (by rw [← coe_limMap_apply, hy, Submodule.coe_zero])
  -- `x` is compatible because `f` is injective on products and commutes with the shifts.
  have hxlim : x ∈ F.lim := by
    rw [lim_eq_ker, LinearMap.mem_ker]
    refine productMap_injective hf ?_
    rw [← shift_natural_apply, hx, map_zero]
    exact LinearMap.mem_ker.1 (G.lim_eq_ker ▸ y.property)
  exact ⟨⟨x, hxlim⟩, Subtype.ext <| (coe_limMap_apply f _).trans hx⟩

/-- If `lim¹ A` vanishes in a levelwise exact sequence `A → B → C`, every compatible
family in `C` that lifts to a family in `B` also lifts to a compatible family in `B`. -/
theorem mem_range_limMap_of_subsingleton_limOne
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    [Subsingleton F.limOne] (z : H.lim) (y : G.Product) (hy : productMap g y = z) :
    z ∈ LinearMap.range (limMap g) := by
  -- The shift of `y` comes from `A`, and is the image of a shift since `lim¹ A = 0`, so `y` can be
  -- corrected by the image of a family of `A` to a compatible family that still maps to `z`.
  obtain ⟨w, hw, hgw⟩ := Function.Exact.exists_apply_eq_zero_and_apply_eq_of_surjective
    (f := (productMap f).toAddMonoidHom) (g := (productMap g).toAddMonoidHom)
    (f' := (productMap f).toAddMonoidHom) (g' := (productMap g).toAddMonoidHom)
    (α := F.shift.toAddMonoidHom) (β := G.shift.toAddMonoidHom) (γ := H.shift.toAddMonoidHom)
    (exact_productMap hfg) (exact_productMap hfg).apply_apply_eq_zero
    (F.subsingleton_limOne_iff.1 ‹_›) (shift_natural_apply f) (shift_natural_apply g) (y := y) <| by
      simpa [hy] using LinearMap.mem_ker.mp (H.lim_eq_ker ▸ z.property)
  refine ⟨⟨y + productMap f w, by rwa [lim_eq_ker, LinearMap.mem_ker]⟩, Subtype.ext ?_⟩
  simpa [hy] using hgw

/-- If `lim¹ A` vanishes, then for a levelwise exact sequence `A → B → C → 0` the map
`lim B → lim C` is surjective. -/
theorem limMap_surjective_of_subsingleton_limOne
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (g.app (op n)).hom) [Subsingleton F.limOne] :
    Function.Surjective (limMap g) := by
  intro z
  obtain ⟨y, hy⟩ := productMap_surjective hg (z : H.Product)
  exact mem_range_limMap_of_subsingleton_limOne hfg z y hy

/-- If `lim¹ K` vanishes, a levelwise exact sequence `K → F → G → H` remains exact
at `lim G`. No levelwise injectivity or surjectivity assumptions are needed. -/
theorem exact_limMap_of_subsingleton_limOne {K : ModuleTower.{v} R} {i : K ⟶ F}
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    [Subsingleton K.limOne] : Function.Exact (limMap f) (limMap g) := by
  refine Function.Exact.of_comp_of_mem_range ?_ fun y hy ↦ ?_
  · rw [← LinearMap.coe_comp, LinearMap.coe_zero_iff, ← limMap_comp, comp_eq_zero_of_exact hfg,
      limMap_zero]
  obtain ⟨x, hx⟩ := (exact_productMap hfg (y : G.Product)).mp
    (by rw [← coe_limMap_apply, hy, Submodule.coe_zero])
  exact mem_range_limMap_of_subsingleton_limOne hif y x hx

/-- In a levelwise exact sequence `K → F → G → H`, vanishing of `lim¹ K` and `lim H`
makes `lim F → lim G` surjective. -/
theorem limMap_surjective_of_exact_of_subsingleton {K : ModuleTower.{v} R} {i : K ⟶ F}
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    [Subsingleton K.limOne] [Subsingleton H.lim] : Function.Surjective (limMap f) := by
  intro y
  exact (exact_limMap_of_subsingleton_limOne hif hfg y).mp (Subsingleton.elim _ _)

/-- In a levelwise exact sequence `K → F → G`, let `x` be a compatible family of `F` killed by
`lim F → lim G`. Then for `n ≤ m`, the `n`-th component of `x` is the image in `Fₙ` of the
transition `Kₘ → Kₙ` applied to some element of `Kₘ`. -/
theorem exists_app_transitionOfLE_eq_of_limMap_eq_zero {K : ModuleTower.{v} R} {i : K ⟶ F}
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom) {x : F.lim}
    (hx : limMap f x = 0) {n m : ℕ} (h : n ≤ m) :
    ∃ k, (i.app (op n)).hom (K.transitionOfLE h k) = (x : F.Product) n := by
  -- The component of `x` at level `m` comes from `Kₘ`; push it down to level `n`.
  obtain ⟨k, hk⟩ := (hif m _).mp (by
    simpa using congrArg (fun y : G.lim ↦ (y : G.Product) m) hx)
  exact ⟨k, by simpa [hk] using LinearMap.congr_fun (app_comp_transitionOfLE i h) k⟩

end Lim

section LimOne

/-- Exactness of `lim¹ A → lim¹ B → lim¹ C` for a levelwise exact sequence `A → B → C → 0`. -/
theorem exact_limOneMap (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (g.app (op n)).hom) :
    Function.Exact (limOneMap f) (limOneMap g) := by
  have hmapQ {P Q : ModuleTower.{v} R} (e : P ⟶ Q) : limOneMap e =
      (LinearMap.range P.shift).mapQ (LinearMap.range Q.shift) (productMap e)
        (range_shift_le_comap e) :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ limOneMap_mk e x
  rw [hmapQ, hmapQ, (exact_productMap hfg).exact_mapQ_iff]
  -- A shift `H.shift (g w)` is the image of the shift `G.shift w`.
  rintro _ ⟨-, z, rfl⟩
  obtain ⟨w, rfl⟩ := productMap_surjective hg z
  exact ⟨G.shift w, LinearMap.mem_range_self _ w, (shift_natural_apply g w).symm⟩

/-- **`lim¹` of an extension.** For a levelwise exact sequence `A → B → C → 0` of towers, if
`lim¹ A` and `lim¹ C` vanish then so does `lim¹ B`. -/
theorem subsingleton_limOne_of_exact
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (g.app (op n)).hom) [Subsingleton F.limOne]
    [Subsingleton H.limOne] : Subsingleton G.limOne :=
  subsingleton_of_forall_eq 0 fun y ↦ by
    obtain ⟨x, rfl⟩ := (exact_limOneMap hfg hg y).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim x 0, map_zero]

end LimOne

section Connecting

/-- `lim A ↪ ∏ₙ Aₙ → ∏ₙ Aₙ` is exact: `lim A` is the kernel of the shift. -/
theorem exact_lim_subtype_shift (F : ModuleTower.{v} R) :
    Function.Exact F.lim.subtype F.shift := by
  rw [lim_eq_ker]
  exact LinearMap.exact_subtype_ker_map F.shift

/-- The shift naturality square of a morphism of towers, over `ℤ` as the snake lemma uses it. -/
private theorem shift_natural_int (f : F ⟶ G) :
    ((productMap f).restrictScalars ℤ).comp (F.shift.restrictScalars ℤ) =
      (G.shift.restrictScalars ℤ).comp ((productMap f).restrictScalars ℤ) :=
  LinearMap.ext fun x ↦ (LinearMap.congr_fun (shift_natural f) x).symm

variable (f g)
variable (hf : ∀ n, Function.Injective (f.app (op n)).hom)
  (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
  (hg : ∀ n, Function.Surjective (g.app (op n)).hom)

/-- The connecting map `lim C → lim¹ A` as a `ℤ`-linear map: the snake lemma for the shift maps
on the short exact sequence of products `0 → ∏ₙ Aₙ → ∏ₙ Bₙ → ∏ₙ Cₙ → 0`, applied over `ℤ`.
The `R`-linear version is `connecting`. -/
private def connectingAux : H.lim →ₗ[ℤ] F.limOne :=
  SnakeLemma.δ' (F.shift.restrictScalars ℤ) (G.shift.restrictScalars ℤ)
    (H.shift.restrictScalars ℤ) ((productMap f).restrictScalars ℤ)
    ((productMap g).restrictScalars ℤ) (exact_productMap hfg)
    ((productMap f).restrictScalars ℤ) ((productMap g).restrictScalars ℤ) (exact_productMap hfg)
    (shift_natural_int f) (shift_natural_int g) (H.lim.subtype.restrictScalars ℤ)
    (exact_lim_subtype_shift H) ((LinearMap.range F.shift).mkQ.restrictScalars ℤ)
    (LinearMap.exact_map_mkQ_range F.shift) (productMap_surjective hg) (productMap_injective hf)

/-- The snake-lemma characterization of `connectingAux`. -/
private theorem connectingAux_apply (c : H.lim) (b : G.Product) (hb : productMap g b = c)
    (a : F.Product) (ha : productMap f a = G.shift b) :
    connectingAux f g hf hfg hg c = Submodule.Quotient.mk a :=
  SnakeLemma.δ'_eq (x := c) (y := b) (hy := hb) (z := a) (hz := ha) ..

/-- The connecting map `lim C → lim¹ A` of the six-term sequence of a levelwise short exact
sequence of towers `0 → A → B → C → 0`. It sends a compatible family `c` to the class of any
family `a` of `A` with `f(a) = δ(b)` for some lift `b` of `c`; see `connecting_apply`. -/
def connecting : H.lim →ₗ[R] F.limOne where
  toFun := connectingAux f g hf hfg hg
  map_add' := map_add _
  map_smul' r c := by
    obtain ⟨b, hb, a, ha⟩ := exists_lift f g hfg hg c
    rw [connectingAux_apply f g hf hfg hg c b hb a ha,
      connectingAux_apply f g hf hfg hg (r • c) (r • b) (by rw [map_smul, hb, Submodule.coe_smul])
        (r • a) (by rw [map_smul, map_smul, ha]),
      RingHom.id_apply, Submodule.Quotient.mk_smul]

/-- **The connecting map of the six-term sequence.** If `b` lifts the compatible family `c` of
`C` and `f(a) = δ(b)`, then `c` is sent to the class of `a` in `lim¹ A`. -/
theorem connecting_apply (c : H.lim) (b : G.Product) (hb : productMap g b = c) (a : F.Product)
    (ha : productMap f a = G.shift b) :
    connecting f g hf hfg hg c = Submodule.Quotient.mk a :=
  connectingAux_apply f g hf hfg hg c b hb a ha

/-- The underlying function of `connecting` is that of the snake-lemma map `connectingAux`. -/
private theorem coe_connecting : ⇑(connecting f g hf hfg hg) = connectingAux f g hf hfg hg :=
  (rfl)

/-- Exactness of `lim B → lim C → lim¹ A`. -/
theorem exact_limMap_connecting : Function.Exact (limMap g) (connecting f g hf hfg hg) := by
  rw [coe_connecting]
  exact SnakeLemma.exact_δ'_right (F.shift.restrictScalars ℤ) (G.shift.restrictScalars ℤ)
    (H.shift.restrictScalars ℤ) ((productMap f).restrictScalars ℤ)
    ((productMap g).restrictScalars ℤ) (exact_productMap hfg)
    ((productMap f).restrictScalars ℤ) ((productMap g).restrictScalars ℤ) (exact_productMap hfg)
    (shift_natural_int f) (shift_natural_int g) (G.lim.subtype.restrictScalars ℤ)
    (exact_lim_subtype_shift G) (H.lim.subtype.restrictScalars ℤ) (exact_lim_subtype_shift H)
    ((LinearMap.range F.shift).mkQ.restrictScalars ℤ) (LinearMap.exact_map_mkQ_range F.shift)
    (productMap_surjective hg) (productMap_injective hf) ((limMap g).restrictScalars ℤ)
    (LinearMap.ext fun x ↦ (coe_limMap_apply g x).symm) Subtype.val_injective

/-- Exactness of `lim C → lim¹ A → lim¹ B`. -/
theorem exact_connecting_limOneMap : Function.Exact (connecting f g hf hfg hg) (limOneMap f) := by
  rw [coe_connecting]
  have hcomm : ((limOneMap f).restrictScalars ℤ).comp
      ((LinearMap.range F.shift).mkQ.restrictScalars ℤ) =
      ((LinearMap.range G.shift).mkQ.restrictScalars ℤ).comp ((productMap f).restrictScalars ℤ) :=
    LinearMap.ext fun x ↦ limOneMap_mk f x
  exact SnakeLemma.exact_δ'_left (F.shift.restrictScalars ℤ) (G.shift.restrictScalars ℤ)
    (H.shift.restrictScalars ℤ) ((productMap f).restrictScalars ℤ)
    ((productMap g).restrictScalars ℤ) (exact_productMap hfg)
    ((productMap f).restrictScalars ℤ) ((productMap g).restrictScalars ℤ) (exact_productMap hfg)
    (shift_natural_int f) (shift_natural_int g) (H.lim.subtype.restrictScalars ℤ)
    (exact_lim_subtype_shift H) ((LinearMap.range F.shift).mkQ.restrictScalars ℤ)
    (LinearMap.exact_map_mkQ_range F.shift) ((LinearMap.range G.shift).mkQ.restrictScalars ℤ)
    (LinearMap.exact_map_mkQ_range G.shift) (productMap_surjective hg) (productMap_injective hf)
    ((limOneMap f).restrictScalars ℤ) hcomm (Submodule.Quotient.mk_surjective _)

/-- **Naturality of the connecting map.** A morphism `(α, β, γ)` from the short exact sequence of
towers `0 → A → B → C → 0` to `0 → A' → B' → C' → 0` gives a commutative square relating the two
connecting maps `lim C → lim¹ A` and `lim C' → lim¹ A'`. -/
theorem connecting_naturality {F' G' H' : ModuleTower.{v} R} {f' : F' ⟶ G'} {g' : G' ⟶ H'}
    (hf' : ∀ n, Function.Injective (f'.app (op n)).hom)
    (hfg' : ∀ n, Function.Exact (f'.app (op n)).hom (g'.app (op n)).hom)
    (hg' : ∀ n, Function.Surjective (g'.app (op n)).hom)
    (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H') (h₁ : f ≫ β = α ≫ f') (h₂ : g ≫ γ = β ≫ g') :
    limOneMap α ∘ₗ connecting f g hf hfg hg = connecting f' g' hf' hfg' hg' ∘ₗ limMap γ := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨b, hb, a, ha⟩ := exists_lift f g hfg hg c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, connecting_apply f g hf hfg hg c b hb a ha,
    limOneMap_mk]
  -- The images `β(b)` and `α(a)` are the lifts computing the connecting map of `γ(c)`.
  refine (connecting_apply f' g' hf' hfg' hg' _ (productMap β b) ?_ (productMap α a) ?_).symm
  · rw [coe_limMap_apply, ← productMap_comp_apply, ← h₂, productMap_comp_apply, hb]
  · rw [← productMap_comp_apply, ← h₁, productMap_comp_apply, ha, shift_natural_apply]

end Connecting

end ModuleTower

end TauCeti
