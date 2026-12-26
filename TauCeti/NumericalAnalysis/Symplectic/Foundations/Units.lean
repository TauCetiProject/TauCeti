/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Tactic
public import Mathlib.Util.AssertNoSorry

/-! # Units & Dimensions

Defines the seven-exponent SI Dimension additive abelian group.

## Implementation Notes

Indexing Quantity by Dimension rejects mismatched addition statically without coercions.
-/

@[expose] public section

namespace PhysProof

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
structure Dimension where
  length : ℤ
  mass : ℤ
  time : ℤ
  current : ℤ
  temperature : ℤ
  amount : ℤ
  luminosity : ℤ
  deriving DecidableEq, Repr

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.dimensionless : Dimension :=
  ⟨0, 0, 0, 0, 0, 0, 0⟩

instance : Zero Dimension where
  zero := Dimension.dimensionless

instance : Add Dimension where
  add d e := ⟨d.length + e.length, d.mass + e.mass, d.time + e.time,
               d.current + e.current, d.temperature + e.temperature,
               d.amount + e.amount, d.luminosity + e.luminosity⟩

instance : Neg Dimension where
  neg d := ⟨-d.length, -d.mass, -d.time, -d.current,
             -d.temperature, -d.amount, -d.luminosity⟩

instance : Sub Dimension where
  sub d e := ⟨d.length - e.length, d.mass - e.mass, d.time - e.time,
               d.current - e.current, d.temperature - e.temperature,
               d.amount - e.amount, d.luminosity - e.luminosity⟩

instance : SMul ℕ Dimension where
  smul n d := ⟨n • d.length, n • d.mass, n • d.time,
                n • d.current, n • d.temperature, n • d.amount, n • d.luminosity⟩

instance : SMul ℤ Dimension where
  smul n d := ⟨n • d.length, n • d.mass, n • d.time,
                n • d.current, n • d.temperature, n • d.amount, n • d.luminosity⟩

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[ext] theorem Dimension.ext {a b : Dimension}
    (h1 : a.length = b.length) (h2 : a.mass = b.mass) (h3 : a.time = b.time)
    (h4 : a.current = b.current) (h5 : a.temperature = b.temperature)
    (h6 : a.amount = b.amount) (h7 : a.luminosity = b.luminosity) : a = b := by
  cases a; cases b; simp_all

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.add_length (a b : Dimension) : (a + b).length = a.length + b.length := rfl
@[simp] theorem Dimension.add_mass (a b : Dimension) : (a + b).mass = a.mass + b.mass := rfl
@[simp] theorem Dimension.add_time (a b : Dimension) : (a + b).time = a.time + b.time := rfl
@[simp] theorem Dimension.add_current (a b : Dimension) : (a + b).current = a.current + b.current :=
  rfl
@[simp] theorem Dimension.add_temperature (a b :
    Dimension) : (a + b).temperature = a.temperature + b.temperature := rfl
@[simp] theorem Dimension.add_amount (a b : Dimension) : (a + b).amount = a.amount + b.amount := rfl
@[simp] theorem Dimension.add_luminosity (a b :
    Dimension) : (a + b).luminosity = a.luminosity + b.luminosity := rfl
@[simp] theorem Dimension.neg_length (a : Dimension) : (-a).length = -a.length := rfl
@[simp] theorem Dimension.neg_mass (a : Dimension) : (-a).mass = -a.mass := rfl
@[simp] theorem Dimension.neg_time (a : Dimension) : (-a).time = -a.time := rfl
@[simp] theorem Dimension.neg_current (a : Dimension) : (-a).current = -a.current := rfl
@[simp] theorem Dimension.neg_temperature (a : Dimension) : (-a).temperature = -a.temperature := rfl
@[simp] theorem Dimension.neg_amount (a : Dimension) : (-a).amount = -a.amount := rfl
@[simp] theorem Dimension.neg_luminosity (a : Dimension) : (-a).luminosity = -a.luminosity := rfl
@[simp] theorem Dimension.zero_length : (0 : Dimension).length = 0 := rfl
@[simp] theorem Dimension.zero_mass : (0 : Dimension).mass = 0 := rfl
@[simp] theorem Dimension.zero_time : (0 : Dimension).time = 0 := rfl
@[simp] theorem Dimension.zero_current : (0 : Dimension).current = 0 := rfl
@[simp] theorem Dimension.zero_temperature : (0 : Dimension).temperature = 0 := rfl
@[simp] theorem Dimension.zero_amount : (0 : Dimension).amount = 0 := rfl
@[simp] theorem Dimension.zero_luminosity : (0 : Dimension).luminosity = 0 := rfl
@[simp] theorem Dimension.nsmul_length (n : ℕ) (a : Dimension) : (n • a).length = n • a.length :=
  rfl
@[simp] theorem Dimension.nsmul_mass (n : ℕ) (a : Dimension) : (n • a).mass = n • a.mass := rfl
@[simp] theorem Dimension.nsmul_time (n : ℕ) (a : Dimension) : (n • a).time = n • a.time := rfl
@[simp] theorem Dimension.nsmul_current (n : ℕ) (a : Dimension) : (n • a).current = n • a.current :=
  rfl
@[simp] theorem Dimension.nsmul_temperature (n :
    ℕ) (a : Dimension) : (n • a).temperature = n • a.temperature := rfl
@[simp] theorem Dimension.nsmul_amount (n : ℕ) (a : Dimension) : (n • a).amount = n • a.amount :=
  rfl
@[simp] theorem Dimension.nsmul_luminosity (n :
    ℕ) (a : Dimension) : (n • a).luminosity = n • a.luminosity := rfl
@[simp] theorem Dimension.zsmul_length (n : ℤ) (a : Dimension) : (n • a).length = n • a.length :=
  rfl
@[simp] theorem Dimension.zsmul_mass (n : ℤ) (a : Dimension) : (n • a).mass = n • a.mass := rfl
@[simp] theorem Dimension.zsmul_time (n : ℤ) (a : Dimension) : (n • a).time = n • a.time := rfl
@[simp] theorem Dimension.zsmul_current (n : ℤ) (a : Dimension) : (n • a).current = n • a.current :=
  rfl
@[simp] theorem Dimension.zsmul_temperature (n :
    ℤ) (a : Dimension) : (n • a).temperature = n • a.temperature := rfl
@[simp] theorem Dimension.zsmul_amount (n : ℤ) (a : Dimension) : (n • a).amount = n • a.amount :=
  rfl
@[simp] theorem Dimension.zsmul_luminosity (n :
    ℤ) (a : Dimension) : (n • a).luminosity = n • a.luminosity := rfl
@[simp] theorem Dimension.sub_length (a b : Dimension) : (a - b).length = a.length - b.length := rfl
@[simp] theorem Dimension.sub_mass (a b : Dimension) : (a - b).mass = a.mass - b.mass := rfl
@[simp] theorem Dimension.sub_time (a b : Dimension) : (a - b).time = a.time - b.time := rfl
@[simp] theorem Dimension.sub_current (a b : Dimension) : (a - b).current = a.current - b.current :=
  rfl
@[simp] theorem Dimension.sub_temperature (a b :
    Dimension) : (a - b).temperature = a.temperature - b.temperature := rfl
@[simp] theorem Dimension.sub_amount (a b : Dimension) : (a - b).amount = a.amount - b.amount := rfl
@[simp] theorem Dimension.sub_luminosity (a b :
    Dimension) : (a - b).luminosity = a.luminosity - b.luminosity := rfl

instance : AddCommGroup Dimension where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  nsmul := (· • ·)
  zsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp <;> ring
  zsmul_neg' n a := by
    ext <;> change -(↑(n + 1) : ℤ) * _ = -(↑(n + 1) * _) <;> ring

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.length_ : Dimension := ⟨1, 0, 0, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.mass_ : Dimension := ⟨0, 1, 0, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.time_ : Dimension := ⟨0, 0, 1, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.velocity : Dimension := ⟨1, 0, -1, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.acceleration : Dimension := ⟨1, 0, -2, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.force : Dimension := ⟨1, 1, -2, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.energy : Dimension := ⟨2, 1, -2, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.action : Dimension := ⟨2, 1, -1, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.charge : Dimension := ⟨0, 0, 1, 1, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.temperature_ : Dimension := ⟨0, 0, 0, 0, 1, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.frequency : Dimension := ⟨0, 0, -1, 0, 0, 0, 0⟩

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.temperature_length :
    Dimension.temperature_.length = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.temperature_mass :
    Dimension.temperature_.mass = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.temperature_time :
    Dimension.temperature_.time = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.temperature_current :
    Dimension.temperature_.current = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.temperature_temperature :
    Dimension.temperature_.temperature = 1 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.temperature_amount :
    Dimension.temperature_.amount = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.temperature_luminosity :
    Dimension.temperature_.luminosity = 0 := rfl

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.frequency_length :
    Dimension.frequency.length = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.frequency_mass :
    Dimension.frequency.mass = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.frequency_time :
    Dimension.frequency.time = -1 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.frequency_current :
    Dimension.frequency.current = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.frequency_temperature :
    Dimension.frequency.temperature = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.frequency_amount :
    Dimension.frequency.amount = 0 := rfl
/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
@[simp] theorem Dimension.frequency_luminosity :
    Dimension.frequency.luminosity = 0 := rfl

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
theorem Dimension.frequency_add_time :
    Dimension.frequency + Dimension.time_ = 0 := by
  ext <;> simp [Dimension.frequency, Dimension.time_]

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.power : Dimension := ⟨2, 1, -3, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.pressure : Dimension := ⟨-1, 1, -2, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.area : Dimension := ⟨2, 0, 0, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.volume : Dimension := ⟨3, 0, 0, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.current_ : Dimension := ⟨0, 0, 0, 1, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.amount_ : Dimension := ⟨0, 0, 0, 0, 0, 1, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.luminosity_ : Dimension := ⟨0, 0, 0, 0, 0, 0, 1⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.momentum : Dimension := ⟨1, 1, -1, 0, 0, 0, 0⟩

/-- Defines `Dimension` (Dimension) in Units & Dimensions. -/
def Dimension.angularMomentum : Dimension := Dimension.action

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
theorem Dimension.force_add_velocity :
    Dimension.force + Dimension.velocity = Dimension.power := by
  ext <;> simp [Dimension.force, Dimension.velocity, Dimension.power]

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
theorem Dimension.pressure_add_area :
    Dimension.pressure + Dimension.area = Dimension.force := by
  ext <;> simp [Dimension.pressure, Dimension.area, Dimension.force]

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
theorem Dimension.momentum_add_velocity :
    Dimension.momentum + Dimension.velocity = Dimension.energy := by
  ext <;> simp [Dimension.momentum, Dimension.velocity, Dimension.energy]

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
theorem Dimension.energy_add_time :
    Dimension.energy + Dimension.time_ = Dimension.action := by
  ext <;> simp [Dimension.energy, Dimension.time_, Dimension.action]

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
theorem Dimension.momentum_add_frequency :
    Dimension.momentum + Dimension.frequency = Dimension.force := by
  ext <;> simp [Dimension.momentum, Dimension.frequency, Dimension.force]

/-- Establishes `Dimension` (Dimension) in Units & Dimensions. -/
theorem Dimension.current_add_time :
    Dimension.current_ + Dimension.time_ = Dimension.charge := by
  ext <;> simp [Dimension.current_, Dimension.time_, Dimension.charge]

/-- Defines `Quantity` (Quantity) in Units & Dimensions. -/
@[ext]
structure Quantity (d : Dimension) where
  val : ℝ

namespace Quantity

/-- Defines `ofReal` (of Real) in Units & Dimensions. -/
def ofReal (d : Dimension) (r : ℝ) : Quantity d := ⟨r⟩

/-- Establishes `val_ofReal` (val of Real) in Units & Dimensions. -/
@[simp] theorem val_ofReal (d : Dimension) (r : ℝ) :
    (ofReal d r).val = r := rfl

instance (d : Dimension) : Zero (Quantity d) := ⟨⟨0⟩⟩

instance (d : Dimension) : Add (Quantity d) :=
  ⟨fun q r => ⟨q.val + r.val⟩⟩

instance (d : Dimension) : Neg (Quantity d) := ⟨fun q => ⟨-q.val⟩⟩

instance (d : Dimension) : Sub (Quantity d) :=
  ⟨fun q r => ⟨q.val - r.val⟩⟩

instance (d : Dimension) : SMul ℝ (Quantity d) :=
  ⟨fun r q => ⟨r * q.val⟩⟩

/-- Establishes `val_zero` (val zero) in Units & Dimensions. -/
@[simp] theorem val_zero (d : Dimension) : (0 : Quantity d).val = 0 := rfl
@[simp] theorem val_add {d : Dimension} (q r : Quantity d) :
    (q + r).val = q.val + r.val := rfl
/-- Establishes `val_neg` (val neg) in Units & Dimensions. -/
@[simp] theorem val_neg {d : Dimension} (q : Quantity d) :
    (-q).val = -q.val := rfl
/-- Establishes `val_sub` (val sub) in Units & Dimensions. -/
@[simp] theorem val_sub {d : Dimension} (q r : Quantity d) :
    (q - r).val = q.val - r.val := rfl
/-- Establishes `val_smul` (val smul) in Units & Dimensions. -/
@[simp] theorem val_smul {d : Dimension} (r : ℝ) (q : Quantity d) :
    (r • q).val = r * q.val := rfl

/-- Defines `mul` (mul) in Units & Dimensions. -/
def mul {d e : Dimension} (q : Quantity d) (r : Quantity e) :
    Quantity (d + e) :=
  ⟨q.val * r.val⟩

/-- Establishes `val_mul` (val mul) in Units & Dimensions. -/
@[simp] theorem val_mul {d e : Dimension} (q : Quantity d) (r : Quantity e) :
    (q.mul r).val = q.val * r.val := rfl

/-- Defines `div` (div) in Units & Dimensions. -/
noncomputable def div {d e : Dimension} (q : Quantity d) (r : Quantity e) :
    Quantity (d + (-e)) :=
  ⟨q.val / r.val⟩

/-- Establishes `val_div` (val div) in Units & Dimensions. -/
@[simp] theorem val_div {d e : Dimension} (q : Quantity d) (r : Quantity e) :
    (q.div r).val = q.val / r.val := rfl

/-- Defines `zpow` (zpow) in Units & Dimensions. -/
noncomputable def zpow {d : Dimension} (q : Quantity d) (n : ℤ) :
    Quantity (n • d) :=
  ⟨q.val ^ n⟩

/-- Establishes `val_zpow` (val zpow) in Units & Dimensions. -/
@[simp] theorem val_zpow {d : Dimension} (q : Quantity d) (n : ℤ) :
    (q.zpow n).val = q.val ^ n := rfl

/-- Defines `cast` (cast) in Units & Dimensions. -/
def cast {d e : Dimension} (_h : d = e) (q : Quantity d) : Quantity e :=
  ⟨q.val⟩

/-- Establishes `val_cast` (val cast) in Units & Dimensions. -/
@[simp] theorem val_cast {d e : Dimension} (h : d = e) (q : Quantity d) :
    (q.cast h).val = q.val := rfl

end Quantity

example (E : Quantity Dimension.energy) (t : Quantity Dimension.time_) :
    Quantity Dimension.action :=
  (E.mul t).cast Dimension.energy_add_time

example (a b : Quantity Dimension.energy) :
    (a + b).val = a.val + b.val := by simp

example (r : ℝ) (E : Quantity Dimension.energy) :
    (r • E).val = r * E.val := by simp

end PhysProof

end
